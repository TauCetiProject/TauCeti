/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FundamentalGroup
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality.Path
public import TauCeti.Analysis.AbsoluteValue.Place
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion
import TauCeti.AlgebraicGeometry.FiniteEtale.BaseChange
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import TauCeti.CategoryTheory.Galois.Homomorphism
import TauCeti.FieldTheory.Hilbertian.SeveralParameters.LocalConditions
import TauCeti.RingTheory.Etale.FieldFiber

/-!
# Hilbert irreducibility for étale fundamental groups

Let `K` be a number field and `W` a nonempty open subscheme of the affine space `𝔸^σ` over `K`, for
a finite set `σ` of coordinates. A finite étale cover of `W` that is connected has a connected fibre
at some rational point `a` of `W`, which can be chosen with image in given nonempty open subsets of
the `K_w^σ` for finitely many places `w` of `K`. The cover need not be geometrically connected: for
the constant cover `W_D` given by a finite extension `D / K` the fibre is `Spec D` at every rational
point.

In terms of fundamental groups, let `φ : π₁(W, x) → H` be a homomorphism with open kernel. A
rational point `a` of `W` and an étale path from a geometric point over `a` to `x` give a
homomorphism from the absolute Galois group of `K` to `π₁(W, x)`, and the statement is that for some
`a` as above its composite with `φ` has the same image as `φ`. The point `a` does not depend on the
path. It is found by applying the first statement to a single connected cover, on whose geometric
fibre a subgroup of `π₁(W, x)` is transitive only if it surjects onto the image of `φ`.

Suppose moreover that `φ` is surjective and that `H` has a quotient `q : H → Gal(D/K)`, for a normal
extension `D / K`, compatible with the projection of `π₁(W, x)` to the absolute Galois group. Then
the specialized homomorphism `s : Gal(Kˢ/K) → H` is surjective and carries `Gal(Kˢ/D)` onto the
kernel of `q`. Indeed `q ∘ s` is the restriction to `D`, since the rational point splits the
projection to the absolute Galois group, so `Gal(Kˢ/D)` is the preimage under `s` of the kernel of
`q`.

The only arithmetic input is that the points of `K^σ` satisfying the local conditions meet all
Hilbert sets: for every polynomial irreducible over `K(T_σ)` and every nonzero `g ∈ K[T_σ]`, some
such point `t` with `g(t) ≠ 0` keeps the polynomial irreducible. All three statements are therefore
proved first over an arbitrary field `K`, for the points with coordinates in any set `T ⊆ K^σ` with
this property. For a Hilbertian field `K` of characteristic zero one can take `T = K^σ`, by
`TauCeti.IsHilbertian.exists_eval_ne_zero_forall_irreducible_map_eval`.

An open subset of the `K_w`-points of `W` is an open subset of `K_w^σ`, so the local conditions
include all nonempty open conditions on `W(K_w)`.

## Main results

Over an arbitrary field, for a set `T` of points meeting all Hilbert sets:

* `TauCeti.FiniteEtaleScheme.exists_mem_connectedSpace_pullback`: a connected finite étale cover of
  `W` has a connected fibre at some rational point with coordinates in `T`.
* `TauCeti.FiniteEtaleScheme.exists_mem_forall_range_comp_mapAutFiberPath_eq`: the specialization
  of `φ` at some such point has the same image as `φ`.
* `TauCeti.FiniteEtaleScheme.exists_mem_forall_surjective_and_map_fixingSubgroup_eq_ker`: the
  specialization of a surjective `φ` with a compatible quotient `H → Gal(D/K)` is surjective and
  carries `Gal(Kˢ/D)` onto the kernel.

Over a number field, with local conditions at finitely many places:

* `TauCeti.FiniteEtaleScheme.exists_rationalPoint_connectedSpace_pullback`: a connected finite étale
  cover of `W` has a connected fibre at some rational point satisfying the local conditions.
* `TauCeti.FiniteEtaleScheme.exists_rationalPoint_forall_range_comp_mapAutFiberPath_eq`: the
  specialization of `φ` at some such point has the same image as `φ`.
* `TauCeti.FiniteEtaleScheme.hilbert_full_quotient`: for a surjective `φ` and a compatible quotient
  `H → Gal(D/K)`, the specialization `Gal(Kˢ/K) → H` is surjective and carries `Gal(Kˢ/D)` onto the
  kernel.

## References

* J.-P. Serre, *Topics in Galois Theory*, §§3.3 and 3.5.
* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, 2026, Lemma 8.3.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Polynomial PreGaloisCategory
open scoped TensorProduct

universe u

namespace TauCeti.FiniteEtaleScheme

section Hilbert

/-! ### Rational points in a set meeting all Hilbert sets -/

variable {K : Type u} [Field K] {σ : Type u} [Finite σ] {W : Scheme.{u}}
  (j : W ⟶ 𝔸(σ; Spec (.of K))) [IsOpenImmersion j] {T : Set (σ → K)}
  (hT : ∀ f : (MvPolynomial σ K)[X],
    Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))) →
      ∀ g : MvPolynomial σ K, g ≠ 0 →
        ∃ t ∈ T, MvPolynomial.eval t g ≠ 0 ∧ Irreducible (f.map (MvPolynomial.eval t)))

include hT

/-- **Connected fibres of finite étale covers over a set meeting all Hilbert sets.** Let `W` be an
open subscheme of affine space over a field `K` and `Y` a connected finite étale cover of `W`. Let
`T` be a set of points of `K^σ` that contains, for every polynomial irreducible over the field
`K(T_σ)` and every nonzero `g`, a point `t` with `g(t) ≠ 0` at which the polynomial stays
irreducible. Then there is a rational point `a` of `W`, with coordinates in `T`, such that the fibre
of `Y` at `a` is connected. -/
theorem exists_mem_connectedSpace_pullback (Y : FiniteEtaleScheme W) [ConnectedSpace Y.obj.left] :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧ t ∈ T ∧
      ConnectedSpace ((pullback a).obj Y).obj.left := by
  obtain ⟨y⟩ : Nonempty Y.obj.left := inferInstance
  have : IsIntegral Y.obj.left := TauCeti.AlgebraicGeometry.Smooth.isIntegral_of_connectedSpace
    (Y.obj.hom ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K))
  -- Restrict `Y` to a principal open `Spec A`, for `A = K[T_σ][1/g]`, meeting the image of `Y`.
  obtain ⟨g, i, -, hi, hij, z, hz⟩ := IsOpenImmersion.exists_comp_eq_specMap_away
    (j ≫ (AffineSpace.SpecIso σ (.of K)).hom) (Y.obj.hom y)
  let A := Localization.Away g
  obtain ⟨B, ⟨e⟩⟩ := (essSurj_spec (.of A)).mem_essImage ((pullback i).obj Y)
  -- The restriction is an open subscheme of `Y`, so its coordinate ring is a domain.
  have : IsDomain B.unop.obj := by
    obtain ⟨z', -, -⟩ :=
      Scheme.exists_preimage_of_isPullback (isPullback_pullbackFst i Y) y z hz.symm
    have : IsOpenImmersion (pullbackFst i Y) :=
      MorphismProperty.of_isPullback (isPullback_pullbackFst i Y).flip hi
    let e' := (specObjObjIso (.of A) B.unop).symm ≪≫ (finiteEtaleSchemeProperty _).ι.mapIso e
    have : Nonempty (Spec (.of B.unop.obj)) := ⟨e'.inv.left z'⟩
    exact (affine_isIntegral_iff _).mp
      (isIntegral_of_isOpenImmersion (e'.hom.left ≫ pullbackFst i Y))
  have hg : g ≠ 0 := by
    rintro rfl
    have := IsLocalization.subsingleton (S := A) (Submonoid.mem_powers (0 : MvPolynomial σ K))
    exact not_subsingleton B.unop.obj (Module.subsingleton A _)
  -- One polynomial `f` controls the fibres of `B`; keep it irreducible at a point `t` of `T` with
  -- `g(t) ≠ 0`.
  obtain ⟨f, -, hf, hfB⟩ := exists_monic_irreducible_map_forall_isField_tensorProduct
    (A := A) (B := B.unop.obj) (Submonoid.powers g)
  obtain ⟨t, htT, htg, ht⟩ := hT f hf g hg
  let ev : A →+* K := IsLocalization.Away.lift g (isUnit_iff_ne_zero.mpr htg)
  let : Algebra A K := ev.toAlgebra
  let : Algebra (MvPolynomial σ K) K := (MvPolynomial.eval t).toAlgebra
  have : IsScalarTower (MvPolynomial σ K) A K :=
    .of_algebraMap_eq fun p ↦ (IsLocalization.Away.lift_eq g _ p).symm
  refine ⟨t, Spec.map (CommRingCat.ofHom ev) ≫ i, ?_, htT, ?_⟩
  · rw [Category.assoc, ← cancel_mono (AffineSpace.SpecIso σ (.of K)).hom, Category.assoc,
      Category.assoc, hij, AffineSpace.homOfAlgebra_specIso_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext <;> simp [ev]
  · -- The fibre at `t` is the spectrum of the field `K ⊗[A] B`.
    let := (hfB K ht).toField
    have : ConnectedSpace
        (PrimeSpectrum ((CommAlgCat.FiniteEtale.baseChange A K).obj B.unop).obj) :=
      -- `baseChange` has underlying ring `K ⊗[A] B` by definition.
      inferInstanceAs (ConnectedSpace (PrimeSpectrum (K ⊗[A] B.unop.obj)))
    have : IsConnected (((CommAlgCat.FiniteEtale.baseChange A K).op ⋙ spec (.of K)).obj B) := by
      rwa [Functor.comp_obj, Functor.op_obj, isConnected_spec_obj_iff]
    exact (isConnected_iff_connectedSpace _).mp <| .of_iso <|
      (baseChangeOpCompSpecIso A K).app B ≪≫ (pullback _).mapIso e ≪≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom ev)) i).app Y).symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ W} {H : Type*} [Group H]
  (φ : Aut (fiber x) →* H) (hφ : IsOpen (φ.ker : Set (Aut (fiber x))))

include hφ

/-- **Specializations with the full image over a set meeting all Hilbert sets.** Let `W` be an open
subscheme of affine space over a field `K` and `φ : π₁(W, x) → H` a homomorphism with open kernel.
Let `T` be a set of points of `K^σ` as in `exists_mem_connectedSpace_pullback`. Then there is a
rational point `a` of `W`, with coordinates in `T`, such that, for every étale path from a geometric
point over `a` to `x`, the composite of `π₁(Spec K) → π₁(W, x)` with `φ` has the same image as
`φ`. -/
theorem exists_mem_forall_range_comp_mapAutFiberPath_eq :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧ t ∈ T ∧
      ∀ {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {z : Spec (.of Ω') ⟶ Spec (.of K)}
        {x₀ : Spec (.of Ω') ⟶ W} (hz : z ≫ a = x₀) (γ : fiber x₀ ≅ fiber x),
        (φ.comp (mapAutFiberPath a hz γ).toMonoidHom).range = φ.range := by
  have : Nonempty W := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have : IrreducibleSpace W := j.isOpenEmbedding.irreducibleSpace
  obtain ⟨Y, hY, hYG⟩ := exists_isConnected_forall_codisjoint (fiber x) hφ
  have := (isConnected_iff_connectedSpace Y).mp hY
  obtain ⟨t, a, hat, htT, ha⟩ := exists_mem_connectedSpace_pullback j hT Y
  refine ⟨t, a, hat, htT, fun hz γ ↦ ?_⟩
  rw [MonoidHom.range_comp, Subgroup.map_eq_range_iff]
  exact hYG _ ((isPretransitive_range_mapAutFiberPath_iff a hz γ Y).mpr
    (FiberFunctor.isPretransitive_of_isConnected _ _))

variable (hφs : Function.Surjective φ) {Ks : Type u} [Field Ks] [Algebra K Ks] [IsSepClosed Ks]
  [IsGalois K Ks] {y : Spec (.of Ω) ⟶ Spec (.of K)}
  (hy : x ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K) = y)
  (δ : fiber (Spec.algebraMap K Ks) ≅ fiber y) (D : IntermediateField K Ks) [Normal K D]
  (q : H →* Gal(D/K))
  (hq : ∀ τ, q (φ τ) = AlgEquiv.restrictNormalHom D (autFiberEquivGal δ (mapAutFiber _ hy τ)))

include hφs hq

/-- **A rational specialization with the full quotient over a set meeting all Hilbert sets.** This
is `hilbert_full_quotient` over an arbitrary field `K`, with the local conditions replaced by the
condition that the coordinates of the rational point lie in a set `T` of points of `K^σ` as in
`exists_mem_connectedSpace_pullback`. -/
theorem exists_mem_forall_surjective_and_map_fixingSubgroup_eq_ker :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧ t ∈ T ∧
      ∀ {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {z : Spec (.of Ω') ⟶ Spec (.of K)}
        {x₀ : Spec (.of Ω') ⟶ W} (hz : z ≫ a = x₀)
        (hx₀ : x₀ ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K) = z) (γ : fiber x₀ ≅ fiber x),
        let s : Gal(Ks/K) →* H := φ.comp ((mapAutFiberSection _ a hz hx₀ hy γ).toMonoidHom.comp
          (autFiberEquivGal δ).symm.toMonoidHom)
        Function.Surjective s ∧ D.fixingSubgroup.map s = q.ker := by
  obtain ⟨t, a, hat, htT, ha⟩ := exists_mem_forall_range_comp_mapAutFiberPath_eq j hT φ hφ
  have hap : a ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K) = 𝟙 _ := by
    rw [reassoc_of% hat, AffineSpace.homOfAlgebra_over, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨t, a, hat, htT, fun hz hx₀ γ ↦ ?_⟩
  intro s
  have hsec : Function.Surjective (φ.comp (mapAutFiberSection _ a hz hx₀ hy γ).toMonoidHom) := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_mapAutFiberSection,
      ← MonoidHom.range_comp, ha hz γ, MonoidHom.range_eq_top]
    exact hφs
  have hs : Function.Surjective s := hsec.comp (autFiberEquivGal δ).symm.surjective
  have hqs : q.comp s = AlgEquiv.restrictNormalHom D := by
    ext1 τ
    simp [s, hq, mapAutFiber_mapAutFiberSection _ a hz hx₀ hy hap γ, -autFiberEquivGal_symm_apply]
  refine ⟨hs, ?_⟩
  rw [← IntermediateField.restrictNormalHom_ker, ← hqs, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective hs]

end Hilbert

/-! ### Number fields and local conditions -/

variable {K : Type u} [Field K] [NumberField K] {σ : Type u} [Finite σ] {W : Scheme.{u}}
  (j : W ⟶ 𝔸(σ; Spec (.of K))) [IsOpenImmersion j] (S : Finset (AbsoluteValue.Place K))
  {V : (w : AbsoluteValue.Place K) → Set (σ → w.val.Completion)} (hV : ∀ w ∈ S, IsOpen (V w))
  (hVne : ∀ w ∈ S, (V w).Nonempty)

include hV hVne

omit [Finite σ] in
/-- Over a number field, the points satisfying nonempty open conditions at finitely many places meet
all Hilbert sets: the hypothesis of the theorems above. -/
private theorem exists_mem_setOf_eval_ne_zero_and_irreducible_map_eval (f : (MvPolynomial σ K)[X])
    (hf : Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))))
    (g : MvPolynomial σ K) (hg : g ≠ 0) :
    ∃ t ∈ {t : σ → K | ∀ w ∈ S, (fun i ↦ algebraMap K w.val.Completion (t i)) ∈ V w},
      MvPolynomial.eval t g ≠ 0 ∧ Irreducible (f.map (MvPolynomial.eval t)) := by
  obtain ⟨t, htg, ht, htV⟩ :=
    exists_eval_ne_zero_forall_irreducible_map_eval_forall_algebraMap_mem (s := {f})
      (by simpa using hf) hg S hV hVne
  exact ⟨t, htV, htg, (ht f (Finset.mem_singleton_self f)).2⟩

/-- **Hilbert irreducibility for finite étale covers.** Let `W` be an open subscheme of affine space
over a number field `K` and `Y` a connected finite étale cover of `W`. For a finite set `S` of
places of `K` and nonempty open subsets `V w` of `K_w^σ` there is a rational point `a` of `W`, with
coordinates `t ∈ K^σ` that lie in `V w` for all `w ∈ S`, such that the fibre of `Y` at `a` is
connected. -/
theorem exists_rationalPoint_connectedSpace_pullback (Y : FiniteEtaleScheme W)
    [ConnectedSpace Y.obj.left] :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧
      (∀ w ∈ S, (fun i ↦ algebraMap K w.val.Completion (t i)) ∈ V w) ∧
      ConnectedSpace ((pullback a).obj Y).obj.left :=
  exists_mem_connectedSpace_pullback j
    (exists_mem_setOf_eval_ne_zero_and_irreducible_map_eval S hV hVne) Y

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ W} {H : Type*} [Group H]
  (φ : Aut (fiber x) →* H) (hφ : IsOpen (φ.ker : Set (Aut (fiber x))))

include hφ

/-- **Hilbert irreducibility for quotients of the fundamental group.** Let `W` be an open subscheme
of affine space over a number field `K` and `φ : π₁(W, x) → H` a homomorphism with open kernel. For
finitely many nonempty open conditions `V w ⊆ K_w^σ` there is a rational point `a` of `W` satisfying
them such that, for every étale path from a geometric point over `a` to `x`, the composite of
`π₁(Spec K) → π₁(W, x)` with `φ` has the same image as `φ`. -/
theorem exists_rationalPoint_forall_range_comp_mapAutFiberPath_eq :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧
      (∀ w ∈ S, (fun i ↦ algebraMap K w.val.Completion (t i)) ∈ V w) ∧
      ∀ {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {z : Spec (.of Ω') ⟶ Spec (.of K)}
        {x₀ : Spec (.of Ω') ⟶ W} (hz : z ≫ a = x₀) (γ : fiber x₀ ≅ fiber x),
        (φ.comp (mapAutFiberPath a hz γ).toMonoidHom).range = φ.range :=
  exists_mem_forall_range_comp_mapAutFiberPath_eq j
    (exists_mem_setOf_eval_ne_zero_and_irreducible_map_eval S hV hVne) φ hφ

variable (hφs : Function.Surjective φ) {Ks : Type u} [Field Ks] [Algebra K Ks] [IsSepClosed Ks]
  [IsGalois K Ks] {y : Spec (.of Ω) ⟶ Spec (.of K)}
  (hy : x ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K) = y)
  (δ : fiber (Spec.algebraMap K Ks) ≅ fiber y) (D : IntermediateField K Ks) [Normal K D]
  (q : H →* Gal(D/K))
  (hq : ∀ τ, q (φ τ) = AlgEquiv.restrictNormalHom D (autFiberEquivGal δ (mapAutFiber _ hy τ)))

include hφs hq

/-- **A rational specialization with the full quotient and prescribed local conditions.** Let `W` be
an open subscheme of affine space over a number field `K`, with a geometric point `x`, and let
`φ : π₁(W, x) → H` be a surjection with open kernel. Let `Kˢ` be a separable closure of `K`, `D` a
normal subextension and `q : H → Gal(D/K)` a homomorphism such that `q ∘ φ` is the arithmetic
projection `π₁(W, x) → π₁(Spec K, x) ≃ Gal(Kˢ/K) → Gal(D/K)`, where the isomorphism is that of an
étale path `δ`.

For finitely many nonempty open conditions `V w ⊆ K_w^σ` there is a rational point `a` of `W`
satisfying them such that, for every étale path `γ` in `W` from a geometric point `x₀` over `a` to
`x`, the specialization homomorphism `s : Gal(Kˢ/K) → H`, given by the section of
`π₁(W, x) → π₁(Spec K, x)` attached to `a` and `γ`, is surjective, and the image under `s` of
`Gal(Kˢ/D)` is the kernel of `q`. The hypothesis `hx₀` holds automatically, as `a` is a rational
point. -/
theorem hilbert_full_quotient :
    ∃ (t : σ → K) (a : Spec (.of K) ⟶ W), a ≫ j = AffineSpace.homOfAlgebra K t ∧
      (∀ w ∈ S, (fun i ↦ algebraMap K w.val.Completion (t i)) ∈ V w) ∧
      ∀ {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {z : Spec (.of Ω') ⟶ Spec (.of K)}
        {x₀ : Spec (.of Ω') ⟶ W} (hz : z ≫ a = x₀)
        (hx₀ : x₀ ≫ j ≫ 𝔸(σ; Spec (.of K)) ↘ Spec (.of K) = z) (γ : fiber x₀ ≅ fiber x),
        let s : Gal(Ks/K) →* H := φ.comp ((mapAutFiberSection _ a hz hx₀ hy γ).toMonoidHom.comp
          (autFiberEquivGal δ).symm.toMonoidHom)
        Function.Surjective s ∧ D.fixingSubgroup.map s = q.ker :=
  exists_mem_forall_surjective_and_map_fixingSubgroup_eq_ker j
    (exists_mem_setOf_eval_ne_zero_and_irreducible_map_eval S hV hVne) φ hφ hφs hy δ D q hq

end TauCeti.FiniteEtaleScheme
