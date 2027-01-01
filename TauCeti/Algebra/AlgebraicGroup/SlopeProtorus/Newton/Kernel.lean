/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.GaloisDescent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import TauCeti.Algebra.Bialgebra.Hom.Basic

/-!
# Classes with trivial Newton morphism

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its arithmetic Frobenius, and `G` an affine group over `E`. Kottwitz's set `B(G)`
consists of the `σ`-conjugacy classes in `G(Breve E)`. The Newton morphism `ν_b : D → G_{Breve E}`
of `b ∈ G(Breve E)` changes by conjugation when `b` changes in its class, so whether `ν_b` is
trivial depends only on the class of `b`. This file studies the set of classes with trivial Newton
morphism, the *Newton kernel* of `G`. It is the fibre of the Newton map over the trivial
homomorphism.

The class of `b` is in the Newton kernel exactly when the isocrystals attached to `b` and the
representations of `G` have only the slope `0`. Such a class is basic, and the converse holds if
the center of `G` is finite, for instance if `G` is semisimple, or if `G` is of finite type and has
no nontrivial central cocharacter over `E`. If `G` is commutative, then `B(G)` is a group, and `x`
is in the Newton kernel if `x ^ n` is for some `n ≠ 0`. So all classes of finite order are in the
Newton kernel. If a commutative `G` of finite type has no nontrivial cocharacter over `E`, for
instance if `G` is an anisotropic torus, then the Newton kernel is all of `B(G)`.

Smoothness of `G` is not assumed here, and finite type only for the statements on
cocharacters. If `G` is smooth, then the Newton kernel is the image of
`H¹(Gal(E^{ur}/E), G(E^{ur}))`, see
`TauCeti.MaxUnramifiedCompletion.range_nonabelianH1ToKottwitzSet`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet.newtonKernel`: the set of classes in `B(G)` with
  trivial Newton morphism.

## Main results

All names except `BialgHom.mapDomain_mem_newtonKernel` and `IsOfFinOrder.mem_newtonKernel`, which
are in the root namespace for dot notation, are in the namespace
`TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

* `mk_mem_newtonKernel_iff`: the class of `b` is in the Newton kernel exactly when `ν_b` is trivial.
* `BialgHom.mapDomain_mem_newtonKernel`, `mapDomain_mem_newtonKernel_iff`: functoriality in `G`,
  with an equivalence for a closed immersion.
* `mk_mem_newtonKernel_iff_slopeSpace_eq_top`: the criterion in terms of the slope space of slope
  `0` of the regular representation, and `slopeSpace_eq_top_of_mk_mem_newtonKernel`: the consequence
  for every representation.
* `isBasic_of_mem_newtonKernel`, `isBasic_iff_mem_newtonKernel`: classes in the Newton kernel are
  basic, and conversely if the center of `G` is finite.
* `isBasic_iff_mem_newtonKernel_of_forall_cocharacter`: for `G` of finite type, the converse holds
  if every central cocharacter of `G` over `E` is trivial.
* `mk_mapDomain_mem_newtonKernel_iff`: for a homomorphism `f : G → G'`, the image of the class of
  `b` is in the Newton kernel of `G'` exactly when `ν_b` factors through the kernel of `f`.
* `isBasic_iff_mapDomain_mem_newtonKernel`: if the kernel of `f` is the center of `G`, then a class
  is basic exactly when its image is in the Newton kernel of `G'`.
* `one_mem_newtonKernel`, `mul_mem_newtonKernel`, `inv_mem_newtonKernel_iff`,
  `pow_mem_newtonKernel_iff`, `IsOfFinOrder.mem_newtonKernel`: the identity, products, inverses,
  powers and classes of finite order, for commutative `G`.
* `mem_newtonKernel_of_forall_cocharacter`, `mem_newtonKernel_of_smul_eq_inv`: every class is in the
  Newton kernel if `G` is commutative of finite type and has no nontrivial cocharacter over `E`, or
  if `G` splits over `M` and an automorphism of `M` over `E` inverts the characters.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§4–5.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
-/

public section

open CategoryTheory ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion.KottwitzSet

universe v

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

section Semiring

variable (E) (H : Type*) [Semiring H] [HopfAlgebra E H]

/-- **The Newton kernel** of `G`: the set of classes in Kottwitz's set `B(G)` with trivial Newton
morphism, that is, for which the trivial homomorphism `D → G` over `E` is a rational Newton
representative. By `mk_mem_newtonKernel_iff`, the Newton morphism of every element of such a class
is trivial. -/
def newtonKernel : Set (KottwitzSet E H) :=
  {x | x.IsNewtonRepresentative
    ((Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
      (Bialgebra.counitBialgHom E H))}

variable {E H}

/-- A class is in the Newton kernel exactly when the trivial homomorphism is a rational Newton
representative of it. -/
theorem mem_newtonKernel_iff_isNewtonRepresentative {x : KottwitzSet E H} :
    x ∈ newtonKernel E H ↔ x.IsNewtonRepresentative
      ((Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
        (Bialgebra.counitBialgHom E H)) :=
  Iff.rfl

/-- **Functoriality of the Newton kernel.** For a homomorphism `G → G'`, the map `B(G) → B(G')`
sends the Newton kernel of `G` to that of `G'`. -/
theorem _root_.BialgHom.mapDomain_mem_newtonKernel {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    (f : H' →ₐc[E] H) {x : KottwitzSet E H} (hx : x ∈ newtonKernel E H) :
    AlgHom.TwistedConjClasses.mapDomain _ f x ∈ newtonKernel E H' := by
  have h := IsNewtonRepresentative.mapDomain hx f
  rwa [BialgHom.unitBialgHom_comp_counitBialgHom_comp] at h

/-- **The class of `b` is in the Newton kernel exactly when `ν_b` is trivial.** -/
@[simp]
theorem mk_mem_newtonKernel_iff {b : WithConv (H →ₐ[E] Breve E)} :
    (.mk _ b : KottwitzSet E H) ∈ newtonKernel E H ↔
      newtonHom b =
        (Bialgebra.unitBialgHom (Breve E) (SlopeProtorus.CoordinateRing (Breve E))).comp
          (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) := by
  rw [mem_newtonKernel_iff_isNewtonRepresentative, isNewtonRepresentative_def]
  refine ⟨?_, fun h ↦ ⟨b, rfl, by
    rw [h, BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom]⟩⟩
  rintro ⟨c, hc, h⟩
  -- For some `g`, the action of `g` maps the slope space of slope `0` for `c`, which is everything,
  -- onto the one for `b`. The shorter way through `isNewtonRepresentative_mk_iff` is not available,
  -- because conjugation by a point is defined only for a commutative coordinate ring.
  obtain ⟨g, rfl⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.1 hc.symm
  rw [BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom,
    newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top 0] at h
  rw [newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top 0,
    ← Comodule.map_pointsAction_slopeSpace_semilinearEndOfPoint, h, Submodule.map_top,
    LinearEquiv.range]

/-- **The Newton kernel under a closed immersion.** Let `f` be the coordinate map of a closed
immersion `G → G'`. A class in `B(G)` is in the Newton kernel of `G` exactly when its image is in
the Newton kernel of `G'`. -/
theorem mapDomain_mem_newtonKernel_iff {H' : Type*} [Semiring H'] [HopfAlgebra E H']
    {f : H' →ₐc[E] H} (hf : Function.Surjective f) {x : KottwitzSet E H} :
    AlgHom.TwistedConjClasses.mapDomain _ f x ∈ newtonKernel E H' ↔ x ∈ newtonKernel E H := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  simpa only [AlgHom.TwistedConjClasses.mapDomain_mk, mk_mem_newtonKernel_iff,
    BialgHom.unitBialgHom_comp_counitBialgHom_comp,
    BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom] using
    newtonHom_mapDomain_eq_iff hf (c := b) (ν' :=
      (Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
        (Bialgebra.counitBialgHom E H))

/-! ### The slope criterion -/

/-- **Slope `0` for a class in the Newton kernel.** If the class of `b` is in the Newton kernel,
then for every representation `V` of `G` the slope space of slope `0` of the isocrystal attached to
`b` and `V` is everything. This space does not depend on the parameter `π`
(`LinearMap.slopeSpace_zero`), which is therefore arbitrary. If `π` is a uniformizer of `E`, then
the slope spaces are independent, and the conclusion says that `0` is the only slope. -/
theorem slopeSpace_eq_top_of_mk_mem_newtonKernel {b : WithConv (H →ₐ[E] Breve E)}
    (hb : (.mk _ b : KottwitzSet E H) ∈ newtonKernel E H) (V : Type*) [AddCommMonoid V] [Module E V]
    [Comodule E H V] (π : Breve E) :
    (Comodule.semilinearEndOfPoint V (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace π 0 =
      ⊤ := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) (Breve E)
  rw [← b.weightSpace_newtonHom_one, mk_mem_newtonKernel_iff.1 hb]
  exact (DiagonalizableGroup.weightSpace_unitBialgHom_comp_counitBialgHom (R := Breve E)
    (C := Breve E ⊗[E] H) _ 1).trans (ite_eq_left rfl)

/-- **The slope criterion for the Newton kernel.** The class of `b` is in the Newton kernel exactly
when the slope space of slope `0` of the isocrystal attached to `b` and the regular representation
of `G` is everything. The parameter `π` is arbitrary. If it is a uniformizer of `E`, then this says
that `0` is the only slope, as in `slopeSpace_eq_top_of_mk_mem_newtonKernel`. -/
theorem mk_mem_newtonKernel_iff_slopeSpace_eq_top {b : WithConv (H →ₐ[E] Breve E)}
    (π : Breve E) :
    (.mk _ b : KottwitzSet E H) ∈ newtonKernel E H ↔
      (Comodule.semilinearEndOfPoint H (frobenius E : Breve E →ₐ[E] Breve E) b).slopeSpace π 0 =
        ⊤ :=
  mk_mem_newtonKernel_iff.trans
    (newtonHom_eq_unitBialgHom_comp_counitBialgHom_iff_slopeSpace_eq_top π)

/-! ### Commutative groups -/

variable (E H) in
/-- For a commutative group, the identity of `B(G)` is in the Newton kernel. -/
@[simp]
theorem one_mem_newtonKernel [Coalgebra.IsCocomm E H] : 1 ∈ newtonKernel E H := by
  rw [← map_one (AlgHom.TwistedConjClasses.mkHom _), AlgHom.TwistedConjClasses.mkHom_apply,
    mem_newtonKernel_iff_isNewtonRepresentative]
  exact isNewtonRepresentative_mk_one E H

end Semiring

section Commutative

variable {H : Type*} [CommSemiring H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]
  {x : KottwitzSet E H}

open _root_.TauCeti.Bialgebra.TensorProduct in
/-- For a commutative group, the Newton kernel is closed under products. -/
theorem mul_mem_newtonKernel {y : KottwitzSet E H} (hx : x ∈ newtonKernel E H)
    (hy : y ∈ newtonKernel E H) : x * y ∈ newtonKernel E H := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  obtain ⟨c, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ y
  -- The point `t = (b, c)` of `G × G` has trivial Newton morphism, since its components do.
  obtain ⟨t, ht⟩ := AffineGroup.Product.pointsMulEquiv.surjective (b, c)
  rw [AffineGroup.Product.pointsMulEquiv_apply, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  have key : (.mk _ t : KottwitzSet E (H ⊗[E] H)) ∈ newtonKernel E (H ⊗[E] H) := by
    rw [mk_mem_newtonKernel_iff] at hx hy ⊢
    refine baseChange_bialgHom_ext ?_ ?_
    · rw [newtonHom_comp_map, hx, BialgHom.unitBialgHom_comp_counitBialgHom_comp]
    · rw [newtonHom_comp_map, hy, BialgHom.unitBialgHom_comp_counitBialgHom_comp]
  -- Multiplication `G × G → G` is a homomorphism, and it sends `t` to `b * c`.
  have hmul : BialgHom.mapDomain (Bialgebra.comulBialgHom E H) t =
      BialgHom.mapDomain includeLeft t * BialgHom.mapDomain includeRight t := by
    have hl : projectLeft.comp (Bialgebra.comulBialgHom E H) = .id E H :=
      BialgHom.ext projectLeft_comul
    have hr : projectRight.comp (Bialgebra.comulBialgHom E H) = .id E H :=
      BialgHom.ext projectRight_comul
    rw [← AffineGroup.Product.mapDomain_projectLeft_mul_projectRight, hl, hr,
      BialgHom.mapDomain_id, MonoidHom.id_apply, MonoidHom.id_apply]
  rw [← AlgHom.TwistedConjClasses.mkHom_apply, ← AlgHom.TwistedConjClasses.mkHom_apply, ← map_mul,
    ← hmul, AlgHom.TwistedConjClasses.mkHom_apply, ← AlgHom.TwistedConjClasses.mapDomain_mk]
  exact BialgHom.mapDomain_mem_newtonKernel _ key

/-- For a commutative group, a class is in the Newton kernel exactly when its inverse is. -/
@[simp]
theorem inv_mem_newtonKernel_iff : x⁻¹ ∈ newtonKernel E H ↔ x ∈ newtonKernel E H := by
  -- Inversion on `B(G)` is induced by the homomorphism `g ↦ g⁻¹` of `G`.
  have key {z : KottwitzSet E H} (hz : z ∈ newtonKernel E H) : z⁻¹ ∈ newtonKernel E H := by
    obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ z
    rw [← AlgHom.TwistedConjClasses.mkHom_apply, ← map_inv, AlgHom.TwistedConjClasses.mkHom_apply,
      ← BialgHom.mapDomain_antipodeBialgHom_apply, ← AlgHom.TwistedConjClasses.mapDomain_mk]
    exact BialgHom.mapDomain_mem_newtonKernel _ hz
  exact ⟨fun h ↦ inv_inv x ▸ key h, key⟩

/-- **The Newton kernel of a commutative group is saturated**: for `n ≠ 0`, a class is in the Newton
kernel exactly when its `n`-th power is. -/
@[simp]
theorem pow_mem_newtonKernel_iff {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ newtonKernel E H ↔ x ∈ newtonKernel E H := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [← AlgHom.TwistedConjClasses.mkHom_apply, ← map_pow]
  simp only [AlgHom.TwistedConjClasses.mkHom_apply, mk_mem_newtonKernel_iff,
    WithConv.newtonHom_pow]
  exact SlopeProtorus.scale_comp_eq_unitBialgHom_comp_counitBialgHom_iff (Breve E)
    (H := Breve E ⊗[E] H) (Nat.cast_ne_zero.2 hn)

/-- For a commutative group, every class of finite order is in the Newton kernel. -/
theorem _root_.IsOfFinOrder.mem_newtonKernel (hx : IsOfFinOrder x) : x ∈ newtonKernel E H := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact (pow_mem_newtonKernel_iff hn.ne').1 (h ▸ one_mem_newtonKernel E H)

end Commutative

/-! ### Comparison with basic classes -/

section CommRing

variable {H : Type*} [CommRing H] [HopfAlgebra E H] {x : KottwitzSet E H}

/-- Classes in the Newton kernel are basic, because the trivial homomorphism is central. -/
theorem isBasic_of_mem_newtonKernel (hx : x ∈ newtonKernel E H) : x.IsBasic := by
  rw [(mem_newtonKernel_iff_isNewtonRepresentative.1 hx).isBasic_iff,
    ← ofConv_toConv (BialgHom.comp _ _), ← BialgHom.convOne_def, BialgHom.toAlgHom_convOne]
  exact HopfAlgebra.isCentralPoint_one

/-- **If every central homomorphism `D → G` over `E` is trivial, then the basic classes are the
classes in the Newton kernel**, because a basic class has a central rational Newton
representative. -/
theorem isBasic_iff_mem_newtonKernel_of_forall_isCentralPoint
    (h : ∀ ν : H →ₐc[E] SlopeProtorus.CoordinateRing E,
      HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) →
        ν = (Bialgebra.unitBialgHom E (SlopeProtorus.CoordinateRing E)).comp
          (Bialgebra.counitBialgHom E H)) :
    x.IsBasic ↔ x ∈ newtonKernel E H := by
  refine ⟨fun hx ↦ ?_, isBasic_of_mem_newtonKernel⟩
  obtain ⟨ν, hν, hc⟩ := isBasic_iff_exists_isNewtonRepresentative_isCentralPoint.1 hx
  exact mem_newtonKernel_iff_isNewtonRepresentative.2 (h ν hc ▸ hν)

/-- **If `G` is of finite type and every central cocharacter of `G` over `E` is trivial, then the
basic classes are the classes in the Newton kernel.** For reductive `G` the hypothesis says that the
center is anisotropic. A positive multiple of a central homomorphism from the slope protorus is a
central cocharacter. -/
theorem isBasic_iff_mem_newtonKernel_of_forall_cocharacter [Algebra.FiniteType E H]
    (h : ∀ l : H →ₐc[E] LaurentPolynomial E,
      HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) → l = trivialCocharacter E H) :
    x.IsBasic ↔ x ∈ newtonKernel E H := by
  refine isBasic_iff_mem_newtonKernel_of_forall_isCentralPoint fun ν hν ↦ ?_
  obtain ⟨n, hn, l, hl, -⟩ := SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq ν
  exact (SlopeProtorus.eq_trivialCocharacter_iff_of_character_comp_eq one_ne_zero
    (Nat.cast_ne_zero.2 hn.ne') hl).1
      (h l (SlopeProtorus.isCentralPoint_of_character_one_comp_eq hl hν))

/-- **If a commutative group `G` of finite type has no nontrivial cocharacter over `E`, then every
class in `B(G)` is in the Newton kernel.** For a torus the hypothesis says that it is
anisotropic. -/
theorem mem_newtonKernel_of_forall_cocharacter [Coalgebra.IsCocomm E H] [Algebra.FiniteType E H]
    (h : ∀ l : H →ₐc[E] LaurentPolynomial E, l = trivialCocharacter E H) (x : KottwitzSet E H) :
    x ∈ newtonKernel E H :=
  (isBasic_iff_mem_newtonKernel_of_forall_cocharacter fun l _ ↦ h l).1 (isBasic_of_isCocomm x)

/-- **If an automorphism inverts the characters of `G`, then every class in `B(G)` is in the Newton
kernel.** Here `G` splits over an `E`-algebra `M` with connected spectrum, for instance an extension
field, and the automorphism `γ` of `M` over `E` acts on the characters of `G` over `M`. If `G` is
the norm-one torus of a separable quadratic extension `M` of `E`, then the nontrivial automorphism
of `M` has this property. -/
theorem mem_newtonKernel_of_smul_eq_inv {M : Type*} [CommRing M] [ConnectedSpace (PrimeSpectrum M)]
    [Algebra E M] (hsplit : MultiplicativeType.SplitsOver E M H) {γ : M ≃ₐ[E] M}
    (hγ : ∀ χ : MultiplicativeType.CharacterGroup E M H, γ • χ = χ⁻¹) (x : KottwitzSet E H) :
    x ∈ newtonKernel E H := by
  have : Nontrivial M := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  have := hsplit.isCocomm
  refine (isBasic_iff_mem_newtonKernel_of_forall_isCentralPoint fun ν _ ↦ ?_).1
    (isBasic_of_isCocomm x)
  -- The map of characters induced by `ν` is invariant under `γ`, so its values are their own
  -- inverses in the torsion-free group `ℚ`.
  refine BialgHom.splitCharacterMap_injective hsplit (MonoidHom.ext fun χ ↦ ?_)
  have h := ν.splitCharacterMap_smul γ χ
  rw [hγ, map_inv, inv_eq_self] at h
  rw [h, ← ofConv_toConv (BialgHom.comp _ _), ← BialgHom.convOne_def,
    BialgHom.splitCharacterMap_one, one_apply]

/-- **If the center of `G` is finite, for instance if `G` is semisimple, then the basic classes are
the classes in the Newton kernel**, because every homomorphism from the slope protorus to the finite
center is trivial. -/
theorem isBasic_iff_mem_newtonKernel
    [Module.Finite E (CommHopfAlgCat.centerCoordinateHopfAlgebra (.of E H))] :
    x.IsBasic ↔ x ∈ newtonKernel E H := by
  refine isBasic_iff_mem_newtonKernel_of_forall_isCentralPoint fun ν hc ↦ ?_
  have hker := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker (.of E H) _
    (.of E (SlopeProtorus.CoordinateRing E)) _).1
      ((CommHopfAlgCat.mem_centerPointsSubgroup_iff _ _ _).2 hc)
  rw [← Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom
      (CommHopfAlgCat.centerDefiningIdeal (.of E H)).toIdeal ν hker,
    (Bialgebra.Quotient.liftBialgHom _ ν hker).eq_unitBialgHom_comp_counitBialgHom_of_finite,
    BialgHom.unitBialgHom_comp_counitBialgHom_comp]

end CommRing

section Kernel

variable {H K : _root_.CommHopfAlgCat.{v} E} {f : H ⟶ K}

/-- **The Newton kernel under a homomorphism.** Let `f` be the coordinate map of a homomorphism
`G → G'`. The image of the class of `b` in `B(G')` is in the Newton kernel of `G'` exactly when
`ν_b` factors through the scheme-theoretic kernel of `G → G'`. -/
theorem mk_mapDomain_mem_newtonKernel_iff {b : WithConv (K →ₐ[E] Breve E)} :
    (.mk _ (BialgHom.mapDomain f.hom b) : KottwitzSet E H) ∈ newtonKernel E H ↔
      ∀ x ∈ CommHopfAlgCat.kernelHopfIdeal f, newtonHom b (1 ⊗ₜ x) = 0 := by
  rw [mk_mem_newtonKernel_iff, ← newtonHom_comp_map]
  exact f.comp_map_id_eq_unitBialgHom_comp_counitBialgHom_iff _

/-- **Basic classes and the quotient by the center.** Let `f` be the coordinate map of a
homomorphism `G → G'` whose scheme-theoretic kernel is the center of `G`, for instance
`G → G / Z(G)`. A class in `B(G)` is basic exactly when its image in `B(G')` is in the Newton kernel
of `G'`. Here `G` need not be connected. -/
theorem isBasic_iff_mapDomain_mem_newtonKernel
    (hf : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal K)
    {x : KottwitzSet E K} :
    x.IsBasic ↔ AlgHom.TwistedConjClasses.mapDomain _ f.hom x ∈ newtonKernel E H := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, mk_mapDomain_mem_newtonKernel_iff, hf]
  exact isBasic_mk_iff_forall_mem_centerDefiningIdeal

end Kernel

end TauCeti.MaxUnramifiedCompletion.KottwitzSet
