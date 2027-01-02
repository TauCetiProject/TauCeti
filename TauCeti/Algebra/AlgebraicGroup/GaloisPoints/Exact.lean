/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# Rational points of an extension of affine groups with smooth kernel

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a field `k`, with `N`
smooth and `G` of finite type. Then `G → Q` is smooth, so `G(kˢ) → Q(kˢ)` is surjective for a
separable closure `kˢ`, and `1 → N(kˢ) → G(kˢ) → Q(kˢ) → 1` is a short exact sequence of discrete
groups with a continuous action of the absolute Galois group. The fixed points are the rational
points, so there is an exact sequence of pointed sets

`G(k) → Q(k) → H¹(k, N) → H¹(k, G) → H¹(k, Q)`.

In particular, if `H¹(k, N)` is trivial then `G(k) → Q(k)` is surjective; this holds without the
assumption that `G` is of finite type. Exactness at `H¹(k, G)` only needs the Galois action on
`G(kˢ)` to be continuous. The groups `Q`, `G` and `N` need not be commutative, and `Q`
and `G` need not be smooth.

## Main definitions

* `TauCeti.CommHopfAlgCat.IsShortExact.connecting`: the connecting map `Q(k) → H¹(k, N)`.

## Main results

* `TauCeti.CommHopfAlgCat.IsShortExact.mulExact_galoisPoints`: exactness of `N(L) → G(L) → Q(L)` for
  any value algebra `L`.
* `TauCeti.CommHopfAlgCat.IsShortExact.isGroupExtension_galoisPoints`: exactness on the points over
  a separably closed field.
* `TauCeti.CommHopfAlgCat.IsShortExact.connecting_eq_connecting_iff`: the fibres of the connecting
  map are the orbits of `G(k)` on `Q(k)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.connecting_eq_one_iff`: a rational point of `Q` lifts to a
  rational point of `G` exactly when its image under the connecting map is trivial.
* `TauCeti.CommHopfAlgCat.IsShortExact.galoisH1Map_eq_one_iff`: a class in `H¹(k, N)` becomes
  trivial in `H¹(k, G)` exactly when it is the image of a rational point of `Q`.
* `TauCeti.CommHopfAlgCat.IsShortExact.galoisH1Map_eq_one_iff_mem_range`: a class in `H¹(k, G)`
  becomes trivial in `H¹(k, Q)` exactly when it comes from `H¹(k, N)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.subsingleton_galoisH1`: if `H¹(k, N)` and `H¹(k, Q)` are
  trivial, then so is `H¹(k, G)`.
* `TauCeti.CommHopfAlgCat.IsShortExact.mapDomain_surjective_of_subsingleton_galoisH1_baseChange`:
  surjectivity on points over a field `F` over `k` for which `H¹(F, N)` is trivial.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4 and III.1.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u v w

/-- **Left exactness on points.** For a short exact sequence `1 → N → G → Q → 1` of affine groups
and any value algebra `L`, the sequence `N(L) → G(L) → Q(L)` is exact. -/
theorem mulExact_galoisPoints {k : Type u} [CommRing k] {Q G N : _root_.CommHopfAlgCat.{v} k}
    {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i) (L : Type w) [CommRing L] [Algebra k L] :
    Function.MulExact (GaloisPoints.map L i.hom) (GaloisPoints.map L p.hom) := fun x ↦ by
  obtain ⟨x, rfl⟩ := (GaloisPoints.equiv k G L).surjective x
  have hx : BialgHom.mapDomain p.hom x = 1 ↔ ∃ n, BialgHom.mapDomain i.hom n = x :=
    SetLike.ext_iff.1 (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of k L)) x
  rw [GaloisPoints.map_equiv, EmbeddingLike.map_eq_one_iff, hx, Set.mem_range,
    (GaloisPoints.equiv k N L).surjective.exists]
  simp only [GaloisPoints.map_equiv, EmbeddingLike.apply_eq_iff_eq]

/-- **Exactness on separably closed points.** A short exact sequence `1 → N → G → Q → 1` of affine
groups with `N` smooth gives a short exact sequence of discrete groups of points over a separably
closed field, equivariant for the automorphisms of that field. -/
theorem isGroupExtension_galoisPoints {k : Type u} [CommRing k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    [Algebra.Smooth k N] (L : Type w) [Field L] [Algebra k L] [IsSepClosed L] :
    NonabelianH1.IsGroupExtension (L ≃ₐ[k] L) (GaloisPoints.map L i.hom)
      (GaloisPoints.map L p.hom) where
  map_smul_left σ x := GaloisPoints.map_smul _ σ x
  map_smul_right σ x := GaloisPoints.map_smul _ σ x
  isEmbedding := GaloisPoints.isEmbedding_map_of_surjective h.surjective
  surjective := GaloisPoints.map_surjective_of_smooth L p h.faithfullyFlat
    (h.smooth_iff_algebraSmooth.2 inferInstance)
  mulExact := h.mulExact_galoisPoints L

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N}
  (h : IsShortExact p i) [Algebra.Smooth k N]

section Connecting

variable [Algebra.FiniteType k G]

/-- **The connecting map `Q(k) → H¹(k, N)`** of a short exact sequence `1 → N → G → Q → 1` of
affine groups over a field with `N` smooth and `G` of finite type: a rational point `x` of `Q`,
lifted to a point `g` of `G` over a separable closure, goes to the class of `σ ↦ g⁻¹ σ(g)`. -/
noncomputable def connecting (x : WithConv (Q →ₐ[k] k)) : GaloisH1 k N :=
  (h.isGroupExtension_galoisPoints (SeparableClosure k)).connecting
    (GaloisPoints.fixedPointsEquiv k Q (SeparableClosure k) x)

/-- The connecting map is that of the extension of discrete groups of points over a separable
closure, whose fixed points are the rational points. -/
theorem connecting_def (x : WithConv (Q →ₐ[k] k)) :
    h.connecting x = (h.isGroupExtension_galoisPoints (SeparableClosure k)).connecting
      (GaloisPoints.fixedPointsEquiv k Q (SeparableClosure k) x) :=
  (rfl)

/-- The connecting map in terms of a lift: if the point `g` of `G` over a separable closure lifts
the rational point `x`, then the image of `x` is the class of any cocycle `c` of `N` with
`c σ = g⁻¹ σ(g)` in `G`. -/
theorem connecting_eq_mk {x : WithConv (Q →ₐ[k] k)} {g : GaloisPoints k G (SeparableClosure k)}
    (hg : GaloisPoints.map _ p.hom g = GaloisPoints.ofRational k Q _ x)
    {c : NonabelianH1.Cocycle (AbsoluteGaloisGroup k) (GaloisPoints k N (SeparableClosure k))}
    (hc : ∀ σ, GaloisPoints.map _ i.hom (c σ) = g⁻¹ * σ • g) : h.connecting x = .mk c :=
  NonabelianH1.IsGroupExtension.connecting_eq_mk _
    (hg.trans (GaloisPoints.coe_fixedPointsEquiv x).symm) hc

/-- The connecting map preserves the base point. -/
@[simp]
theorem connecting_one : h.connecting 1 = 1 := by
  rw [connecting_def, map_one, NonabelianH1.IsGroupExtension.connecting_one]

/-- **The fibres of the connecting map** are the orbits of `G(k)`, acting on `Q(k)` by left
multiplication. -/
theorem connecting_eq_connecting_iff {x y : WithConv (Q →ₐ[k] k)} :
    h.connecting x = h.connecting y ↔
      ∃ g : WithConv (G →ₐ[k] k), BialgHom.mapDomain p.hom g * y = x := by
  rw [connecting_def, connecting_def, NonabelianH1.IsGroupExtension.connecting_eq_connecting_iff,
    GaloisPoints.coe_fixedPointsEquiv, GaloisPoints.coe_fixedPointsEquiv]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun ⟨g, hg⟩ ↦
    ⟨_, (GaloisPoints.fixedPointsEquiv k G (SeparableClosure k) g).property, ?_⟩⟩
  · refine ⟨(GaloisPoints.fixedPointsEquiv k G (SeparableClosure k)).symm ⟨a, ha⟩,
      GaloisPoints.ofRational_injective k Q (SeparableClosure k) ?_⟩
    rw [map_mul, ← GaloisPoints.map_ofRational, GaloisPoints.ofRational_fixedPointsEquiv_symm, hax]
  · rw [GaloisPoints.coe_fixedPointsEquiv, GaloisPoints.map_ofRational, ← map_mul, hg]

/-- **Exactness at `Q(k)`**: a rational point of `Q` lifts to a rational point of `G` exactly when
the connecting map sends it to the base point. -/
theorem connecting_eq_one_iff {x : WithConv (Q →ₐ[k] k)} :
    h.connecting x = 1 ↔ ∃ g : WithConv (G →ₐ[k] k), BialgHom.mapDomain p.hom g = x := by
  rw [← h.connecting_one, connecting_eq_connecting_iff]
  simp only [mul_one]

/-- **Exactness at `H¹(k, N)`**: a class in `H¹(k, N)` becomes trivial in `H¹(k, G)` exactly when it
is the image of a rational point of `Q` under the connecting map. -/
theorem galoisH1Map_eq_one_iff {c : GaloisH1 k N} :
    GaloisH1.map i.hom c = 1 ↔ c ∈ Set.range h.connecting := by
  have hE := h.isGroupExtension_galoisPoints (SeparableClosure k)
  rw [GaloisH1.map_def]
  refine hE.map_eq_one_iff_mem_range_connecting.trans ?_
  exact Set.ext_iff.1 ((GaloisPoints.fixedPointsEquiv k Q _).surjective.range_comp
    hE.connecting).symm c

end Connecting

include h in
/-- **Exactness at `H¹(k, G)`**: if the Galois action on `G(kˢ)` is continuous, for instance if `G`
is of finite type, a class in `H¹(k, G)` becomes trivial in `H¹(k, Q)` exactly when it comes from
`H¹(k, N)`. -/
theorem galoisH1Map_eq_one_iff_mem_range
    [ContinuousSMul (AbsoluteGaloisGroup k) (GaloisPoints k G (SeparableClosure k))]
    {c : GaloisH1 k G} :
    GaloisH1.map p.hom c = 1 ↔ c ∈ Set.range (GaloisH1.map i.hom) := by
  rw [GaloisH1.map_def, GaloisH1.map_def]
  exact (h.isGroupExtension_galoisPoints (SeparableClosure k)).map_eq_one_iff_mem_range_map

include h in
/-- **Triviality of `H¹` passes to extensions**: if `H¹(k, N)` and `H¹(k, Q)` are trivial and the
Galois action on `G(kˢ)` is continuous, for instance if `G` is of finite type, then `H¹(k, G)` is
trivial. -/
theorem subsingleton_galoisH1
    [ContinuousSMul (AbsoluteGaloisGroup k) (GaloisPoints k G (SeparableClosure k))]
    [Subsingleton (GaloisH1 k N)] [Subsingleton (GaloisH1 k Q)] : Subsingleton (GaloisH1 k G) :=
  (h.isGroupExtension_galoisPoints (SeparableClosure k)).subsingleton_nonabelianH1

include h in
/-- If `H¹(k, N)` is trivial, every rational point of `Q` lifts to a rational point of `G`. The
groups `Q` and `G` need not be of finite type. -/
theorem mapDomain_surjective_of_subsingleton_galoisH1 [Subsingleton (GaloisH1 k N)] :
    Function.Surjective (BialgHom.mapDomain (A := k) p.hom) := by
  intro x
  have hE := h.isGroupExtension_galoisPoints (SeparableClosure k)
  obtain ⟨g, hg⟩ := hE.surjective (GaloisPoints.ofRational k Q _ x)
  have hsmooth := h.smooth_iff_algebraSmooth.2 inferInstance
  have hfix (σ : AbsoluteGaloisGroup k) : σ • GaloisPoints.map _ p.hom g =
      GaloisPoints.map _ p.hom g := by rw [hg, GaloisPoints.smul_ofRational]
  have hstab : MulAction.stabilizer (AbsoluteGaloisGroup k) (GaloisPoints.map _ p.hom g) = ⊤ :=
    eq_top_iff.2 fun σ _ ↦ MulAction.mem_stabilizer_iff.2 (hfix σ)
  have hopen := GaloisPoints.isOpen_stabilizer_of_map
    (have := hsmooth.finitePresentation; .of_finitePresentation this)
    (by rw [hstab]; exact isOpen_univ)
  obtain ⟨a, ha, hag⟩ := hE.exists_mem_fixedPoints_apply_eq hfix
    (isLocallyConstant_smul_of_isOpen_stabilizer hopen).continuous
  refine ⟨(GaloisPoints.fixedPointsEquiv k G _).symm ⟨a, ha⟩,
    GaloisPoints.ofRational_injective k Q (SeparableClosure k) ?_⟩
  rw [← GaloisPoints.map_ofRational, GaloisPoints.ofRational_fixedPointsEquiv_symm, hag, hg]

/-- **Lifting points over a field.** Let `1 → N → G → Q → 1` be a short exact sequence of affine
groups over a commutative ring `k`, with `N` smooth, and let `F` be a field over `k` such that
`H¹(F, N)` is trivial. Then every `F`-point of `Q` lifts to an `F`-point of `G`. -/
theorem mapDomain_surjective_of_subsingleton_galoisH1_baseChange {k : Type u} [CommRing k]
    {Q G N : _root_.CommHopfAlgCat.{v} k} {p : Q ⟶ G} {i : G ⟶ N} (h : IsShortExact p i)
    [Algebra.Smooth k N] (F : Type w) [Field F] [Algebra k F]
    [Subsingleton (GaloisH1 F (F ⊗[k] N))] :
    Function.Surjective (BialgHom.mapDomain (A := F) p.hom) := by
  intro x
  let eQ : WithConv (Q →ₐ[k] F) ≃* WithConv (F ⊗[k] Q →ₐ[F] F) :=
    AlgHom.baseChangePointsMulEquiv
  let eG : WithConv (G →ₐ[k] F) ≃* WithConv (F ⊗[k] G →ₐ[F] F) :=
    AlgHom.baseChangePointsMulEquiv
  obtain ⟨g, hg⟩ :=
    (h.baseChange F).mapDomain_surjective_of_subsingleton_galoisH1 (eQ x)
  refine ⟨eG.symm g, eQ.injective ?_⟩
  rw [← hg]
  exact (BialgHom.baseChangePointsMulEquiv_mapDomain p.hom _).trans
    (congrArg _ (eG.apply_symm_apply g))

end TauCeti.CommHopfAlgCat.IsShortExact
