/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.QuasiIso.Basic
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Approximation for `K₀` of complexes modulo quasi-isomorphisms

Let `P ≤ Q` be classes of cochain complexes in an abelian category, both stable under mapping cones
and `P` under the shift by one, such that every complex in `Q` receives a quasi-isomorphism from a
complex in `P`. Then the comparison map `QuasiIsoK0 P →+ QuasiIsoK0 Q`, `[E] ↦ [E]`, is an
isomorphism (`TauCeti.QuasiIsoK0.approximationEquiv`), whose inverse sends `[K]` to `[E]` for any
quasi-isomorphism `E ⟶ K` from a complex in `P`. For instance, `P` may consist of the bounded
complexes of vector bundles on a regular scheme, and `Q` of the bounded complexes of coherent
sheaves. This is the part concerning `K₀` of Waldhausen's approximation theorem.

The point is that the class `[E]` depends only on `K` and is additive in `K`. Morphisms between
complexes in `Q` do not lift to `P`, only mapping cones of morphisms from complexes in `P` do. So
for quasi-isomorphisms `E ⟶ K` and `E' ⟶ K` one resolves the mapping cone of the composite
`E' ⟶ K ⟶ cone (E ⟶ K)` by a complex `Z` in `P`. It is quasi-isomorphic to both `E⟦1⟧` and `E'⟦1⟧`,
which gives `-[E] = [Z] = -[E']`. The same construction for a morphism `E ⟶ K` which is not a
quasi-isomorphism expresses the class of a resolution of its mapping cone, and yields additivity.

## Main definitions

* `TauCeti.QuasiIsoK0.approximationEquiv`: the isomorphism `QuasiIsoK0 P ≃+ QuasiIsoK0 Q`.

## Main results

* `TauCeti.QuasiIsoK0.approximationEquiv_symm_of`: the inverse sends the class of a complex in `Q`
  to the class of any complex in `P` with a quasi-isomorphism to it.

## References

* F. Waldhausen, *Algebraic K-theory of spaces*, in Algebraic and Geometric Topology, Lecture Notes
  in Mathematics 1126 (1985), Theorem 1.6.7.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  in The Grothendieck Festschrift III (1990), Section 1.9.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex ZeroObject

universe w w' v u

namespace TauCeti.QuasiIsoK0

variable {A : Type u} [Category.{v} A] [Abelian A] {P Q : ObjectProperty (CochainComplex A ℤ)}

variable [EssentiallySmall.{w} P.FullSubcategory] [P.IsStableUnderMappingCone]
  [P.IsStableUnderShiftBy (1 : ℤ)] [Q.IsStableUnderMappingCone] (hPQ : P ≤ Q)
  (h : ∀ K, Q K → ∃ (E : CochainComplex A ℤ) (f : E ⟶ K), P E ∧ QuasiIso f)
include hPQ h

/-- Let `a : E ⟶ K` and `g : E' ⟶ K` be morphisms from complexes in `P` to a complex in `Q`, and let
`C` be the mapping cone of `E' ⟶ K ⟶ cone a`. If `g` is a quasi-isomorphism, then `C` receives a
quasi-isomorphism from a complex `Z` in `P` of class `-[E]`. -/
private lemma exists_quasiIso_mappingCone_comp_inr {E E' K : CochainComplex A ℤ} (hE : P E)
    (hE' : P E') (hK : Q K) (a : E ⟶ K) (g : E' ⟶ K) [QuasiIso g] :
    ∃ (Z : CochainComplex A ℤ) (hZ : P Z) (z : Z ⟶ mappingCone (g ≫ mappingCone.inr a)),
      QuasiIso z ∧ (of ⟨Z, hZ⟩ : QuasiIsoK0 P) = -of ⟨E, hE⟩ := by
  obtain ⟨Z, z, hZ, _⟩ := h _ (Q.prop_mappingCone (g ≫ mappingCone.inr a) (hPQ _ hE')
    (Q.prop_mappingCone a (hPQ _ hE) hK))
  -- the mapping cones of the columns of the morphism from `E' ⟶ E' ⟶ 0` to `K ⟶ cone a ⟶ E⟦1⟧`
  -- form a short exact sequence whose first term, the mapping cone of `g`, is acyclic
  let φ : ShortComplex.mk (𝟙 E') (0 : E' ⟶ 0) comp_zero ⟶
      mappingCone.triangleRotateShortComplex a :=
    { τ₁ := g
      τ₂ := g ≫ mappingCone.inr a
      τ₃ := 0
      comm₁₂ := (Category.id_comp _).symm
      comm₂₃ := (Category.assoc _ _ _).trans
        ((congrArg (g ≫ ·) (mappingCone.triangleRotateShortComplex a).zero).trans
          (comp_zero.trans zero_comp.symm)) }
  have hS : (ShortComplex.mk (𝟙 E') (0 : E' ⟶ 0) comp_zero).ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ (inferInstanceAs (IsIso (𝟙 E')))
      (isZero_zero _)).shortExact
  have hφ : QuasiIso (mappingCone.mapShortComplex φ).g :=
    (mappingCone.shortExact_mapShortComplex φ hS
      (mappingCone.shortExact_triangleRotateShortComplex a)).quasiIso_g_iff.mpr
        ((quasiIso_iff_acyclic_mappingCone g).mp inferInstance)
  have : IsIso (mappingCone.inr φ.τ₃) := mappingCone.isIso_inr_of_isZero _ (isZero_zero _)
  let e : (mappingCone.mapShortComplex φ).X₃ ≅ E⟦(1 : ℤ)⟧ := (asIso (mappingCone.inr φ.τ₃)).symm
  let q : mappingCone (g ≫ mappingCone.inr a) ⟶ E⟦(1 : ℤ)⟧ :=
    (mappingCone.mapShortComplex φ).g ≫ e.hom
  have : QuasiIso q := (quasiIso_iff_comp_right _ e.hom).mpr hφ
  have hE₁ := P.le_shift 1 _ hE
  refine ⟨Z, hZ, z, inferInstance, .trans ?_ (of_shift_one hE hE₁)⟩
  exact of_eq_of_quasiIso (z ≫ q) hZ hE₁

/-- Two complexes in `P` with quasi-isomorphisms to the same complex in `Q` have the same class. -/
private lemma of_eq_of_quasiIso_of_quasiIso {E E' K : CochainComplex A ℤ} (hE : P E) (hE' : P E')
    (hK : Q K) (f : E ⟶ K) [QuasiIso f] (g : E' ⟶ K) [QuasiIso g] :
    (of ⟨E, hE⟩ : QuasiIsoK0 P) = of ⟨E', hE'⟩ := by
  obtain ⟨Z, hZ, z, _, hZE⟩ := exists_quasiIso_mappingCone_comp_inr hPQ h hE hE' hK f g
  have := (mappingCone.shortExact_triangleRotateShortComplex
    (g ≫ mappingCone.inr f)).quasiIso_g_iff.mpr
      ((quasiIso_iff_acyclic_mappingCone f).mp inferInstance)
  have hE₁ := P.le_shift 1 _ hE'
  rw [← neg_inj, ← hZE, ← of_shift_one hE' hE₁]
  exact of_eq_of_quasiIso
    (z ≫ (mappingCone.triangleRotateShortComplex (g ≫ mappingCone.inr f)).g) hZ hE₁

/-- Let `a : E ⟶ K` be a morphism from a complex in `P` to a complex in `Q`. For complexes `E'` and
`R` in `P` with quasi-isomorphisms to `K` and to the mapping cone of `a`, `[R] = [E'] - [E]`. -/
private lemma of_eq_sub_of_quasiIso_mappingCone {E E' K R : CochainComplex A ℤ} (hE : P E)
    (hE' : P E') (hK : Q K) (hR : P R) (a : E ⟶ K) (g : E' ⟶ K) [QuasiIso g]
    (r : R ⟶ mappingCone a) [QuasiIso r] :
    (of ⟨R, hR⟩ : QuasiIsoK0 P) = of ⟨E', hE'⟩ - of ⟨E, hE⟩ := by
  obtain ⟨Z, hZ, z, _, hZE⟩ := exists_quasiIso_mappingCone_comp_inr hPQ h hE hE' hK a g
  let S := mappingCone.triangleRotateShortComplex (g ≫ mappingCone.inr a)
  have hE₁ : P (E'⟦(1 : ℤ)⟧) := P.le_shift 1 _ hE'
  have hR₁ : P (R⟦(1 : ℤ)⟧) := P.le_shift 1 _ hR
  -- the mapping cones of the columns of the morphism from `S` to `0 ⟶ E'⟦1⟧ ⟶ E'⟦1⟧` form a short
  -- exact sequence whose last term is acyclic; its first term is `(cone a)⟦1⟧`
  let φ : S ⟶ ShortComplex.mk (0 : 0 ⟶ S.X₃) (𝟙 S.X₃) zero_comp :=
    { τ₁ := 0
      τ₂ := S.g
      τ₃ := 𝟙 _
      comm₁₂ := zero_comp.trans S.zero.symm }
  have hS : (ShortComplex.mk (0 : 0 ⟶ S.X₃) (𝟙 S.X₃) zero_comp).ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_zero _)
      (inferInstanceAs (IsIso (𝟙 S.X₃)))).shortExact
  have hφ : QuasiIso (mappingCone.mapShortComplex φ).f :=
    (mappingCone.shortExact_mapShortComplex φ
      (mappingCone.shortExact_triangleRotateShortComplex _) hS).quasiIso_f_iff.mpr
        ((quasiIso_iff_acyclic_mappingCone (𝟙 S.X₃)).mp inferInstance)
  have : IsIso (mappingCone.triangle φ.τ₁).mor₃ :=
    mappingCone.isIso_triangle_mor₃_of_isZero _ (isZero_zero _)
  let e : (mappingCone a)⟦(1 : ℤ)⟧ ≅ (mappingCone.mapShortComplex φ).X₁ :=
    (asIso (mappingCone.triangle φ.τ₁).mor₃).symm
  let j : (mappingCone a)⟦(1 : ℤ)⟧ ⟶ mappingCone S.g := e.hom ≫ (mappingCone.mapShortComplex φ).f
  have : QuasiIso j := (quasiIso_iff_comp_left e.hom _).mpr hφ
  -- so `R⟦1⟧` and the mapping cone of `Z ⟶ E'⟦1⟧` are both quasi-isomorphic to that of `S.g`
  have := mappingCone.quasiIso_map (z ≫ S.g) S.g z (𝟙 _) (Category.comp_id _)
  have key := of_eq_of_quasiIso_of_quasiIso hPQ h hR₁
    (P.prop_mappingCone (z ≫ S.g) hZ hE₁)
    (Q.prop_mappingCone S.g (Q.prop_mappingCone _ (hPQ _ hE') (Q.prop_mappingCone a (hPQ _ hE) hK))
      (hPQ _ hE₁))
    (r⟦(1 : ℤ)⟧' ≫ j)
    (mappingCone.map (z ≫ S.g) S.g z (𝟙 _) (Category.comp_id _))
  rw [of_shift_one hR, of_mappingCone _ hZ hE₁, of_shift_one hE', hZE] at key
  rw [← neg_inj, key]
  abel

/-- The class in `QuasiIsoK0 P` of a complex in `P` quasi-isomorphic to a given complex in `Q`, as
an additive invariant of the complexes in `Q`. -/
private noncomputable def approximationInvariant : AdditiveInvariant Q (QuasiIsoK0 P) where
  obj K := of ⟨(h _ K.property).choose, (h _ K.property).choose_spec.choose_spec.1⟩
  map_shortExact S hS := by
    obtain ⟨hP₁, _⟩ := (h _ S.X₁.property).choose_spec.choose_spec
    obtain ⟨hP₂, _⟩ := (h _ S.X₂.property).choose_spec.choose_spec
    obtain ⟨hP₃, _⟩ := (h _ S.X₃.property).choose_spec.choose_spec
    let f₁ := (h _ S.X₁.property).choose_spec.choose
    let f₂ := (h _ S.X₂.property).choose_spec.choose
    let f₃ := (h _ S.X₃.property).choose_spec.choose
    -- `S.X₃` is quasi-isomorphic to the mapping cone of the composite `a : E₁ ⟶ S.X₁ ⟶ S.X₂`
    let a := f₁ ≫ (S.map Q.ι).f
    obtain ⟨R, r, hR, _⟩ := h _ (Q.prop_mappingCone a (hPQ _ hP₁) S.X₂.property)
    have := mappingCone.quasiIso_map a (S.map Q.ι).f f₁ (𝟙 _) (Category.comp_id _)
    have := mappingCone.quasiIso_descShortComplex hS
    rw [of_eq_of_quasiIso_of_quasiIso hPQ h hP₃ hR S.X₃.property f₃
        (r ≫ mappingCone.map a (S.map Q.ι).f f₁ (𝟙 _) (Category.comp_id _) ≫
          mappingCone.descShortComplex (S.map Q.ι)),
      of_eq_sub_of_quasiIso_mappingCone hPQ h hP₁ hP₂ S.X₂.property hR a f₂ r]
    abel
  map_quasiIso K L f hf := by
    obtain ⟨hK, _⟩ := (h _ K.property).choose_spec.choose_spec
    obtain ⟨hL, _⟩ := (h _ L.property).choose_spec.choose_spec
    exact of_eq_of_quasiIso_of_quasiIso hPQ h hK hL L.property
      ((h _ K.property).choose_spec.choose ≫ Q.ι.map f) (h _ L.property).choose_spec.choose

variable [EssentiallySmall.{w'} Q.FullSubcategory]

private lemma lift_approximationInvariant_of {E K : CochainComplex A ℤ} (hE : P E) (hK : Q K)
    (f : E ⟶ K) [QuasiIso f] :
    lift (approximationInvariant hPQ h) (of ⟨K, hK⟩) = of ⟨E, hE⟩ := by
  obtain ⟨hK', _⟩ := (h _ hK).choose_spec.choose_spec
  exact (lift_of _ _).trans
    (of_eq_of_quasiIso_of_quasiIso hPQ h hK' hE hK (h _ hK).choose_spec.choose f)

/-- **Approximation.** Let `P ≤ Q` be classes of complexes stable under mapping cones, with `P`
stable under the shift by one, such that every complex in `Q` receives a quasi-isomorphism from a
complex in `P`. Then the comparison homomorphism `[E] ↦ [E]` from `QuasiIsoK0 P` to `QuasiIsoK0 Q`
is an isomorphism. Its inverse sends `[K]` to `[E]` for any quasi-isomorphism `E ⟶ K` from a complex
in `P` (`TauCeti.QuasiIsoK0.approximationEquiv_symm_of`). -/
noncomputable def approximationEquiv : QuasiIsoK0 P ≃+ QuasiIsoK0 Q :=
  (ofLE hPQ).toAddEquiv (lift (approximationInvariant hPQ h))
    (hom_ext fun E ↦ by
      simpa using lift_approximationInvariant_of hPQ h E.property (hPQ _ E.property) (𝟙 E.obj))
    (hom_ext fun K ↦ by
      obtain ⟨E, f, hE, _⟩ := h _ K.property
      rw [AddMonoidHom.comp_apply, lift_approximationInvariant_of hPQ h hE K.property f, ofLE_of]
      exact of_eq_of_quasiIso f _ _)

@[simp]
theorem approximationEquiv_apply (x : QuasiIsoK0 P) : approximationEquiv hPQ h x = ofLE hPQ x := by
  rw [approximationEquiv, AddMonoidHom.toAddEquiv_apply]

/-- The inverse of the approximation isomorphism sends the class of a complex `K` in `Q` to the
class of any complex in `P` with a quasi-isomorphism to `K`. -/
theorem approximationEquiv_symm_of {E K : CochainComplex A ℤ} (hE : P E) (hK : Q K) (f : E ⟶ K)
    [QuasiIso f] : (approximationEquiv hPQ h).symm (of ⟨K, hK⟩) = of ⟨E, hE⟩ := by
  rw [AddEquiv.symm_apply_eq, approximationEquiv_apply, ofLE_of]
  exact (of_eq_of_quasiIso f _ _).symm

end TauCeti.QuasiIsoK0
