/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import TauCeti.FieldTheory.Hilbertian.Basic
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Full-group specialization over Hilbertian fields

Let `f ∈ K(T)[Y]` be separable, with splitting field `L` and Galois group `G = Gal(L/K(T))`. This
file shows that the specialization `f(t, Y) ∈ K[Y]` has Galois group isomorphic to `G` at every
parameter `t` of the Hilbert set of a single irreducible separable polynomial, outside a finite set
of exceptions. Over a Hilbertian field this Hilbert set is infinite, so the Galois group of `f` is
preserved at infinitely many parameters. Preservation of the degree is not enough: `Y² - T` keeps
degree two at `t = 4`, where it splits.

## Main results

* `TauCeti.RationalSpecialization.exists_hilbertSet_diff_subset_full_group`: for separable `f`
  there are an irreducible separable `g ∈ K(T)[Y]` and a finite set `A ⊆ K` such that at every
  `t` in the Hilbert set of `g` outside `A`, the coefficients of `f` are regular, `f(t, Y)` is
  separable of the same degree, and its Galois group is isomorphic to that of `f`. No Hilbertian
  hypothesis is needed.
* `TauCeti.IsHilbertian.infinite_full_group`: over a Hilbertian field, the set of such parameters
  is infinite.

## Implementation notes

The irreducible polynomial is the minimal polynomial `g` of a primitive element `θ` of `L/K(T)`.
Every `σ ∈ G` sends `θ` to `H_σ(θ)` for a polynomial `H_σ ∈ K(T)[Y]`, and every root `α` of `f` is
`P_α(θ)`. At a parameter `t` where all these polynomials have regular coefficients and `g(t, Y)` is
irreducible, the field `L_t = K[Y]/(g(t, Y))` carries the automorphisms `Y ↦ H_σ(t, Y)`, and
`σ ↦ (Y ↦ H_σ(t, Y))` is a homomorphism `G → Aut(L_t/K)`: every polynomial identity modulo `g` with
regular coefficients survives specialization, because `g` is monic. The specialized roots
`P_α(t, θ_t)` are roots of `f(t, Y)`; when they are distinct, this homomorphism is injective, so
`L_t/K` is Galois with group `G` since `[L_t : K] = deg g = |G|`, and `L_t` is the splitting field
of `f(t, Y)`.

## References

* J.-P. Serre, *Topics in Galois Theory*, §3.3, Proposition 3.3.1.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

namespace RationalSpecialization

variable {K : Type*} [Field K] {t : K}

/-! ### Specializing the Galois action on a primitive element -/

section Specialize

variable {L : Type*} [Field L] [Algebra (RatFunc K) L] {θ : L} {g : (regularSubring t)[X]}

/-- Polynomials with coefficients regular at `t` that agree at `θ` have the same specialization
modulo the specialized minimal polynomial of `θ`, provided that the minimal polynomial has
coefficients regular at `t`. -/
private theorem mk_map_eq_of_aeval_eq (hθ : IsIntegral (RatFunc K) θ)
    (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ) {p q : (regularSubring t)[X]}
    (h : aeval θ (p.map (regularSubring t).subtype) = aeval θ (q.map (regularSubring t).subtype)) :
    AdjoinRoot.mk (g.map (regularEval t)) (p.map (regularEval t)) =
      AdjoinRoot.mk (g.map (regularEval t)) (q.map (regularEval t)) := by
  have hinj : Function.Injective (regularSubring t).subtype := Subtype.val_injective
  have hmon : g.Monic := monic_of_injective hinj (hg ▸ minpoly.monic hθ)
  -- `g ∣ p - q` holds over `Rₜ` because `g` is monic and it holds over `K(T)`.
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub]
  refine Polynomial.map_dvd _ ((modByMonic_eq_zero_iff_dvd hmon).mp (map_injective _ hinj ?_))
  rw [map_modByMonic _ hmon, hg, Polynomial.map_zero,
    modByMonic_eq_zero_iff_dvd (minpoly.monic hθ)]
  refine minpoly.dvd _ _ ?_
  rw [Polynomial.map_sub, map_sub, h, sub_self]

private theorem aeval_mk_map (p q : (regularSubring t)[X]) :
    aeval (AdjoinRoot.mk (g.map (regularEval t)) (q.map (regularEval t))) (p.map (regularEval t)) =
      AdjoinRoot.mk (g.map (regularEval t)) ((p.comp q).map (regularEval t)) := by
  rw [AdjoinRoot.aeval_mk, Polynomial.map_comp]

private theorem mk_map_X : AdjoinRoot.mk (g.map (regularEval t)) ((X : (regularSubring t)[X]).map
    (regularEval t)) = AdjoinRoot.root _ := by
  rw [Polynomial.map_X, AdjoinRoot.mk_X]

/-- The specialized minimal polynomial vanishes at the specialization of `H` whenever `H(θ)` is a
conjugate `σ θ` of `θ`. -/
private theorem aeval_mk_map_eq_zero (hθ : IsIntegral (RatFunc K) θ)
    (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ) (σ : L ≃ₐ[RatFunc K] L)
    {H : (regularSubring t)[X]} (hH : aeval θ (H.map (regularSubring t).subtype) = σ θ) :
    aeval (AdjoinRoot.mk (g.map (regularEval t)) (H.map (regularEval t))) (g.map (regularEval t)) =
      0 := by
  rw [aeval_mk_map, mk_map_eq_of_aeval_eq hθ hg (q := 0), Polynomial.map_zero, map_zero]
  rw [Polynomial.map_comp, aeval_comp, hH, Polynomial.map_zero, map_zero, hg, aeval_algEquiv,
    AlgHom.comp_apply, minpoly.aeval, map_zero]

/-- The endomorphism `Y ↦ H(t, Y)` of `K[Y]/(g(t, Y))` specializing a conjugation `θ ↦ σ θ`. -/
private def specAlgHom (hθ : IsIntegral (RatFunc K) θ)
    (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ) (σ : L ≃ₐ[RatFunc K] L)
    (H : (regularSubring t)[X]) (hH : aeval θ (H.map (regularSubring t).subtype) = σ θ) :
    AdjoinRoot (g.map (regularEval t)) →ₐ[K] AdjoinRoot (g.map (regularEval t)) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) _ (by
    rw [Algebra.toRingHom_ofId, ← aeval_def]
    exact aeval_mk_map_eq_zero hθ hg σ hH)

/-- The specialized endomorphism acts on specializations as `σ` acts on values at `θ`. -/
private theorem specAlgHom_mk (hθ : IsIntegral (RatFunc K) θ)
    (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ) (σ : L ≃ₐ[RatFunc K] L)
    {H : (regularSubring t)[X]} (hH : aeval θ (H.map (regularSubring t).subtype) = σ θ)
    {p q : (regularSubring t)[X]}
    (hpq : aeval θ (q.map (regularSubring t).subtype) =
      σ (aeval θ (p.map (regularSubring t).subtype))) :
    specAlgHom hθ hg σ H hH (AdjoinRoot.mk _ (p.map (regularEval t))) =
      AdjoinRoot.mk _ (q.map (regularEval t)) := by
  simp only [specAlgHom, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, ← aeval_def,
    aeval_mk_map]
  refine mk_map_eq_of_aeval_eq hθ hg ?_
  rw [hpq, Polynomial.map_comp, aeval_comp, hH, aeval_algEquiv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom]

variable (hθ : IsIntegral (RatFunc K) θ)
  (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ)
  (H : (L ≃ₐ[RatFunc K] L) → (regularSubring t)[X])
  (hH : ∀ σ, aeval θ ((H σ).map (regularSubring t).subtype) = σ θ)

include hH in
private theorem specAlgHom_comp_inv (σ τ : L ≃ₐ[RatFunc K] L) (hστ : σ * τ = 1) :
    (specAlgHom hθ hg σ (H σ) (hH σ)).comp (specAlgHom hθ hg τ (H τ) (hH τ)) = AlgHom.id _ _ := by
  refine AdjoinRoot.algHom_ext ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, ← mk_map_X, specAlgHom_mk (q := H τ),
    specAlgHom_mk (q := X)]
  all_goals simp [hH, ← AlgEquiv.mul_apply, hστ]

/-- The specialization `σ ↦ (Y ↦ H_σ(t, Y))` of the Galois action, as a group homomorphism into
the automorphisms of `K[Y]/(g(t, Y))`. -/
private def specAut : (L ≃ₐ[RatFunc K] L) →* (AdjoinRoot (g.map (regularEval t)) ≃ₐ[K]
    AdjoinRoot (g.map (regularEval t))) where
  toFun σ := AlgEquiv.ofAlgHom (specAlgHom hθ hg σ (H σ) (hH σ))
    (specAlgHom hθ hg σ⁻¹ (H σ⁻¹) (hH σ⁻¹))
    (specAlgHom_comp_inv hθ hg H hH _ _ (mul_inv_cancel σ))
    (specAlgHom_comp_inv hθ hg H hH _ _ (inv_mul_cancel σ))
  map_one' := by
    refine AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext ?_)
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, ← mk_map_X,
      specAlgHom_mk (q := X), AlgEquiv.one_apply]
    simp
  map_mul' σ τ := by
    refine AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext ?_)
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, AlgEquiv.ofAlgHom_apply,
      AlgEquiv.ofAlgHom_apply, AlgEquiv.ofAlgHom_apply, ← mk_map_X,
      specAlgHom_mk (q := H (σ * τ)), specAlgHom_mk (q := H τ), specAlgHom_mk (q := H (σ * τ))]
    all_goals simp [hH, AlgEquiv.mul_apply]

include hH in
/-- The specialized automorphism of `σ` acts on specializations as `σ` acts on values at `θ`. -/
private theorem specAut_mk (σ : L ≃ₐ[RatFunc K] L) {p q : (regularSubring t)[X]}
    (hpq : aeval θ (q.map (regularSubring t).subtype) =
      σ (aeval θ (p.map (regularSubring t).subtype))) :
    specAut hθ hg H hH σ (AdjoinRoot.mk _ (p.map (regularEval t))) =
      AdjoinRoot.mk _ (q.map (regularEval t)) :=
  specAlgHom_mk hθ hg σ (hH σ) hpq

end Specialize

/-! ### The specialized field is the splitting field of the specialization -/

section SplittingField

variable {f : (RatFunc K)[X]} {θ : f.SplittingField} {g fl : (regularSubring t)[X]}
  (hθ : IsIntegral (RatFunc K) θ)
  (hg : g.map (regularSubring t).subtype = minpoly (RatFunc K) θ)
  (H : (f.SplittingField ≃ₐ[RatFunc K] f.SplittingField) → (regularSubring t)[X])
  (hH : ∀ σ, aeval θ ((H σ).map (regularSubring t).subtype) = σ θ)
  {P : f.SplittingField → (regularSubring t)[X]}
  (hP : ∀ α ∈ f.rootSet f.SplittingField, aeval θ ((P α).map (regularSubring t).subtype) = α)
  (hD : ∀ α ∈ f.rootSet f.SplittingField, ∀ β ∈ f.rootSet f.SplittingField,
    AdjoinRoot.mk (g.map (regularEval t)) ((P α).map (regularEval t)) =
      AdjoinRoot.mk (g.map (regularEval t)) ((P β).map (regularEval t)) → α = β)

include hP hD in
/-- An element of `Gal(f)` whose specialization fixes every specialized root of `f` is trivial,
provided the specialized roots are distinct. -/
private theorem eq_one_of_forall_specAut_mk_eq (σ : f.SplittingField ≃ₐ[RatFunc K] f.SplittingField)
    (hσ : ∀ α ∈ f.rootSet f.SplittingField,
      specAut hθ hg H hH σ (AdjoinRoot.mk _ ((P α).map (regularEval t))) =
        AdjoinRoot.mk _ ((P α).map (regularEval t))) : σ = 1 := by
  -- `σ` fixes every root of `f`, hence the field they generate over `K(T)`.
  refine AlgEquiv.ext fun x ↦ (AlgHom.mem_equalizer σ.toAlgHom (AlgHom.id _ _) x).mp
    ((SetLike.ext_iff.mp ?_ x).mpr Algebra.mem_top)
  rw [eq_top_iff, ← SplittingField.adjoin_rootSet, Algebra.adjoin_le_iff]
  intro α hα
  have hσα : σ α ∈ f.rootSet f.SplittingField := by
    rw [mem_rootSet] at hα ⊢
    refine ⟨hα.1, ?_⟩
    rw [aeval_algEquiv, AlgHom.comp_apply, hα.2, map_zero]
  refine hD _ hσα _ hα ?_
  rw [AlgHom.id_apply, ← hσ α hα, specAut_mk hθ hg H hH σ (by rw [hP _ hσα, hP _ hα])]

include hP hD in
private theorem injective_specAut : Function.Injective (specAut hθ hg H hH) :=
  (injective_iff_map_eq_one _).mpr fun σ hσ ↦
    eq_one_of_forall_specAut_mk_eq hθ hg H hH hP hD σ fun α _ ↦ by rw [hσ, AlgEquiv.one_apply]

variable (hdim : (minpoly (RatFunc K) θ).natDegree = Module.finrank (RatFunc K) f.SplittingField)
  [Fact (Irreducible (g.map (regularEval t)))]

include hθ hdim hg in
private theorem finrank_adjoinRoot :
    Module.finrank K (AdjoinRoot (g.map (regularEval t))) =
      Module.finrank (RatFunc K) f.SplittingField := by
  have hmon : g.Monic := monic_of_injective Subtype.val_injective (hg ▸ minpoly.monic hθ)
  rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible (g.map (regularEval t))).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, hmon.natDegree_map, ← hdim, ← hg,
    natDegree_map_eq_of_injective Subtype.val_injective]

include hP hD hdim in
/-- The specialized Galois action is a bijection onto `Aut(L_t/K)`, and `L_t/K` is Galois. -/
private theorem bijective_specAut (hf : f.Separable) :
    Function.Bijective (specAut hθ hg H hH) ∧
      IsGalois K (AdjoinRoot (g.map (regularEval t))) := by
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hf
  have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (g.map (regularEval t))).ne_zero).finite
  have hinj := injective_specAut hθ hg H hH hP hD
  -- `|Gal(f)| = [L : K(T)] = deg g = [L_t : K] ≥ |Aut(L_t/K)|`, and `specAut` is injective.
  have hle : Nat.card (AdjoinRoot (g.map (regularEval t)) ≃ₐ[K]
      AdjoinRoot (g.map (regularEval t))) ≤ Module.finrank K (AdjoinRoot (g.map (regularEval t))) :=
    Nat.card_eq_fintype_card (α := AdjoinRoot (g.map (regularEval t)) ≃ₐ[K]
      AdjoinRoot (g.map (regularEval t))) ▸ AlgEquiv.card_le
  have hG : Nat.card (f.SplittingField ≃ₐ[RatFunc K] f.SplittingField) =
      Module.finrank K (AdjoinRoot (g.map (regularEval t))) := by
    rw [IsGalois.card_aut_eq_finrank, finrank_adjoinRoot hθ hg hdim]
  refine ⟨hinj.bijective_of_nat_card_le (hG ▸ hle),
    IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm hle ?_)⟩
  exact hG ▸ Nat.card_le_card_of_injective _ hinj

include hθ hg hH hP hD hdim in
/-- The specialized roots of `f` generate `L_t`: an automorphism of `L_t` fixing them comes from
an element of `Gal(f)` fixing every root of `f`. -/
private theorem adjoin_rootSet_eq_top (hf : f.Separable) (ft : K[X])
    (hroot : ∀ α ∈ f.rootSet f.SplittingField,
      AdjoinRoot.mk (g.map (regularEval t)) ((P α).map (regularEval t)) ∈
        ft.rootSet (AdjoinRoot (g.map (regularEval t)))) :
    IntermediateField.adjoin K (ft.rootSet (AdjoinRoot (g.map (regularEval t)))) = ⊤ := by
  obtain ⟨hbij, hgal⟩ := bijective_specAut hθ hg H hH hP hD hdim hf
  have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (g.map (regularEval t))).ne_zero).finite
  set E := IntermediateField.adjoin K (ft.rootSet (AdjoinRoot (g.map (regularEval t))))
  have hfix : E.fixingSubgroup = ⊥ := by
    refine eq_bot_iff.mpr fun φ hφ ↦ ?_
    obtain ⟨σ, rfl⟩ := hbij.2 φ
    rw [Subgroup.mem_bot, eq_one_of_forall_specAut_mk_eq hθ hg H hH hP hD σ fun α hα ↦
      (E.mem_fixingSubgroup_iff _).mp hφ _ (IntermediateField.subset_adjoin _ _ (hroot α hα)),
      map_one]
  rw [← IsGalois.fixedField_fixingSubgroup E, hfix, IntermediateField.fixedField_bot]

variable (hfl : fl.map (regularSubring t).subtype = f)

include hθ hg hH hP hD hdim hfl in
/-- The specialization `f(t, Y)`, if nonzero of the same degree as `f`, is separable, and `L_t` is
its splitting field. -/
private theorem separable_and_isSplittingField (hf : f.Separable)
    (hne : fl.map (regularEval t) ≠ 0) (hdeg : (fl.map (regularEval t)).natDegree = f.natDegree) :
    (fl.map (regularEval t)).Separable ∧
      IsSplittingField K (AdjoinRoot (g.map (regularEval t))) (fl.map (regularEval t)) := by
  classical
  set ft := fl.map (regularEval t)
  set RF := (f.aroots f.SplittingField).toFinset
  have hRF (α) : α ∈ RF ↔ α ∈ f.rootSet f.SplittingField := by rw [rootSet_def, Finset.mem_coe]
  -- The specialized roots `P_α(t, θ_t)` are `deg f` distinct roots of `f(t, Y)` in `L_t`.
  set S := RF.image fun α ↦ AdjoinRoot.mk (g.map (regularEval t)) ((P α).map (regularEval t))
  have hScard : S.card = ft.natDegree := by
    rw [Finset.card_image_of_injOn fun α hα β hβ h ↦ hD α ((hRF α).mp hα) β ((hRF β).mp hβ) h,
      hdeg, ← card_rootSet_eq_natDegree hf (SplittingField.splits f)]
    simp_rw [RF, rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  have hroot (α) (hα : α ∈ f.rootSet f.SplittingField) :
      aeval (AdjoinRoot.mk (g.map (regularEval t)) ((P α).map (regularEval t))) ft = 0 := by
    rw [aeval_mk_map, mk_map_eq_of_aeval_eq hθ hg (q := 0), Polynomial.map_zero, map_zero]
    rw [Polynomial.map_comp, aeval_comp, hP α hα, hfl, Polynomial.map_zero, map_zero,
      (mem_rootSet.mp hα).2]
  have hSroot (x) (hx : x ∈ S) : aeval x ft = 0 := by
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
    exact hroot α ((hRF α).mp hα)
  have hroots : (ft.map (algebraMap K (AdjoinRoot (g.map (regularEval t))))).roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero
      (fun x hx ↦ by rw [eval_map_algebraMap, hSroot x hx]) (by rw [natDegree_map, hScard])
      (Polynomial.map_ne_zero hne)
  refine ⟨separable_of_natDegree_le_card_rootSet (E := AdjoinRoot (g.map (regularEval t))) hne ?_,
    ⟨?_, ?_⟩⟩
  · rw [← hScard]
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    exact Finset.card_le_card fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨hne, hSroot x hx⟩
  · rw [splits_iff_card_roots, hroots, natDegree_map, ← hScard, Finset.card_val]
  · have := (AdjoinRoot.powerBasis (Fact.out : Irreducible (g.map (regularEval t))).ne_zero).finite
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      fun x _ ↦ (Algebra.IsIntegral.isIntegral (R := K) x).isAlgebraic,
      adjoin_rootSet_eq_top hθ hg H hH hP hD hdim hf ft fun α hα ↦
        mem_rootSet.mpr ⟨hne, hroot α hα⟩,
      IntermediateField.top_toSubalgebra]

end SplittingField

/-! ### Full-group specialization -/

section FullGroup

variable {f : (RatFunc K)[X]}

private theorem exists_map_subtype_eq {p : (RatFunc K)[X]}
    (hp : ∀ n, (p.coeff n).denom.eval t ≠ 0) :
    ∃ q : (regularSubring t)[X], q.map (regularSubring t).subtype = p :=
  (mem_lifts _).mp (mem_lifts_subtype_regularSubring_iff.mpr hp)

private theorem specialize_eq_map_regularEval {p : (RatFunc K)[X]} {q : (regularSubring t)[X]}
    (hq : q.map (regularSubring t).subtype = p) : specialize t p = q.map (regularEval t) := by
  rw [← hq, specialize_map_subtype]

/-- The parameters `t` at which the full-group condition holds: the minimal polynomial `g` of a
primitive element `θ` of the splitting field is in the Hilbert set at `t`, the guard of `f` does not
vanish, the polynomials expressing the conjugates of `θ` and the roots of `f` in terms of `θ` have
regular coefficients, and the specialized roots are distinct. -/
private theorem full_group_of_mem_hilbertSet (hf : f.Separable) {θ : f.SplittingField}
    (hdim : (minpoly (RatFunc K) θ).natDegree = Module.finrank (RatFunc K) f.SplittingField)
    {H : (f.SplittingField ≃ₐ[RatFunc K] f.SplittingField) → (RatFunc K)[X]}
    (hH : ∀ σ, aeval θ (H σ) = σ θ) {P : f.SplittingField → (RatFunc K)[X]}
    (hP : ∀ α, aeval θ (P α) = α)
    (hPdeg : ∀ α, (P α).natDegree < (minpoly (RatFunc K) θ).natDegree)
    (hgt : t ∈ hilbertSet {minpoly (RatFunc K) θ}) (hft : (specializationGuard f).eval t ≠ 0)
    (hHt : ∀ σ n, ((H σ).coeff n).denom.eval t ≠ 0)
    (hPt : ∀ α ∈ f.rootSet f.SplittingField, ∀ n, ((P α).coeff n).denom.eval t ≠ 0)
    (hDt : ∀ α ∈ f.rootSet f.SplittingField, ∀ β ∈ f.rootSet f.SplittingField, α ≠ β →
      (specializationGuard (P α - P β)).eval t ≠ 0) :
    (specialize t f).Separable ∧ Nonempty ((specialize t f).Gal ≃* f.Gal) := by
  have hθ : IsIntegral (RatFunc K) θ := .of_finite _ _
  obtain ⟨hgreg, hgdeg, hgirr⟩ := mem_hilbertSet.mp hgt _ rfl
  -- Lift all polynomials involved to polynomials over the ring `Rₜ` of functions regular at `t`.
  obtain ⟨g, hg⟩ := exists_map_subtype_eq hgreg
  obtain ⟨fl, hfl⟩ :=
    exists_map_subtype_eq (eval_denom_coeff_ne_zero_of_eval_specializationGuard_ne_zero hft)
  choose H' hH' using fun σ ↦ exists_map_subtype_eq (hHt σ)
  have hP' (α) : ∃ q : (regularSubring t)[X],
      α ∈ f.rootSet f.SplittingField → q.map (regularSubring t).subtype = P α := by
    by_cases hα : α ∈ f.rootSet f.SplittingField
    · obtain ⟨q, hq⟩ := exists_map_subtype_eq (hPt α hα)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ (hα h).elim⟩
  choose P' hP' using hP'
  have : Fact (Irreducible (g.map (regularEval t))) := ⟨specialize_eq_map_regularEval hg ▸ hgirr⟩
  -- Distinct roots of `f` have distinct specializations, by the guards of the differences.
  have hD (α) (hα : α ∈ f.rootSet f.SplittingField) (β) (hβ : β ∈ f.rootSet f.SplittingField)
      (h : AdjoinRoot.mk (g.map (regularEval t)) ((P' α).map (regularEval t)) =
        AdjoinRoot.mk (g.map (regularEval t)) ((P' β).map (regularEval t))) : α = β := by
    by_contra hne
    have hdvd := AdjoinRoot.mk_eq_mk.mp h
    have hsub : (P' α - P' β).map (regularSubring t).subtype = P α - P β := by
      rw [Polynomial.map_sub, hP' α hα, hP' β hβ]
    rw [← Polynomial.map_sub, ← specialize_eq_map_regularEval hsub] at hdvd
    have hguard := hDt α hα β hβ hne
    refine (natDegree_le_of_dvd hdvd
      (specialize_ne_zero_of_eval_specializationGuard_ne_zero hguard)).not_gt ?_
    rw [natDegree_specialize_of_eval_specializationGuard_ne_zero hguard,
      ← specialize_eq_map_regularEval hg, hgdeg]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (hPdeg α) (hPdeg β))
  have hH'' (σ) : aeval θ ((H' σ).map (regularSubring t).subtype) = σ θ := by rw [hH' σ, hH]
  have hP'' (α) (hα : α ∈ f.rootSet f.SplittingField) :
      aeval θ ((P' α).map (regularSubring t).subtype) = α := by rw [hP' α hα, hP]
  have hne : fl.map (regularEval t) ≠ 0 :=
    specialize_eq_map_regularEval hfl ▸ specialize_ne_zero_of_eval_specializationGuard_ne_zero hft
  have hdeg : (fl.map (regularEval t)).natDegree = f.natDegree :=
    specialize_eq_map_regularEval hfl ▸ natDegree_specialize_of_eval_specializationGuard_ne_zero hft
  obtain ⟨hsep, hsplit⟩ :=
    separable_and_isSplittingField hθ hg H' hH'' hP'' hD hdim hfl hf hne hdeg
  have hbij := (bijective_specAut hθ hg H' hH'' hP'' hD hdim hf).1
  rw [specialize_eq_map_regularEval hfl]
  exact ⟨hsep, ⟨(AlgEquiv.autCongr (IsSplittingField.algEquiv _ _)).symm.trans
    (MulEquiv.ofBijective (specAut hθ hg H' hH'') hbij).symm⟩⟩

/-- **Full-group specialization without a Hilbertian hypothesis.** For a separable `f ∈ K(T)[Y]`
there are an irreducible separable `g ∈ K(T)[Y]` and a finite set `A ⊆ K` such that at every
parameter `t` in the Hilbert set of `g` and outside `A`, the coefficients of `f` are regular at `t`,
the specialization `f(t, Y)` is separable of the same degree as `f`, and its Galois group over `K`
is isomorphic to the Galois group of `f` over `K(T)`. One can take for `g` the minimal polynomial
of a primitive element of the splitting field of `f`. -/
theorem exists_hilbertSet_diff_subset_full_group (hf : f.Separable) :
    ∃ (g : (RatFunc K)[X]) (A : Set K), Irreducible g ∧ g.Separable ∧ A.Finite ∧
      hilbertSet {g} \ A ⊆ {t | (∀ n, (f.coeff n).denom.eval t ≠ 0) ∧
        (specialize t f).natDegree = f.natDegree ∧ (specialize t f).Separable ∧
        Nonempty ((specialize t f).Gal ≃* f.Gal)} := by
  classical
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hf
  set pb := Field.powerBasisOfFiniteOfSeparable (RatFunc K) f.SplittingField
  choose H _ hH using fun σ : f.SplittingField ≃ₐ[RatFunc K] f.SplittingField ↦
    pb.exists_eq_aeval (σ pb.gen)
  choose P hPdeg hP using fun α : f.SplittingField ↦ pb.exists_eq_aeval α
  set R := f.rootSet f.SplittingField
  have hP0 (α) (β) (hβ : β ∈ R \ {α}) : P α - P β ≠ 0 := fun h ↦
    hβ.2 (by rw [Set.mem_singleton_iff, hP α, hP β, sub_eq_zero.mp h])
  -- The exceptional parameters: the poles of the coefficients of the `H σ` and the `P α`, and the
  -- zeros of the guards of `f` and of the differences `P α - P β`.
  let pole (p : (RatFunc K)[X]) : Set K := {t | ∃ n, (p.coeff n).denom.eval t = 0}
  have hpole (p) : (pole p).Finite :=
    (finite_setOf_exists_eval_denom_coeff_eq_zero_or_natDegree_ne p).subset fun _ ht ↦ .inl ht
  let guard (p : (RatFunc K)[X]) : Set K := {t | (specializationGuard p).IsRoot t}
  refine ⟨minpoly _ pb.gen, guard f ∪ (⋃ σ, pole (H σ)) ∪ (⋃ α ∈ R, pole (P α)) ∪
    ⋃ α ∈ R, ⋃ β ∈ R \ {α}, guard (P α - P β), minpoly.irreducible pb.isIntegral_gen,
    Algebra.IsSeparable.isSeparable _ _, ?_, ?_⟩
  · refine (((finite_setOfPred_isRoot (specializationGuard_ne_zero hf.ne_zero)).union
      (Set.finite_iUnion fun _ ↦ hpole _)).union
      ((rootSet_finite _ _).biUnion fun _ _ ↦ hpole _)).union
      ((rootSet_finite _ _).biUnion fun α _ ↦ ((rootSet_finite _ _).sdiff).biUnion fun β hβ ↦
        finite_setOfPred_isRoot (specializationGuard_ne_zero (hP0 α β hβ)))
  rintro t ⟨ht, htA⟩
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at htA
  obtain ⟨⟨⟨hft, hHt⟩, hPt⟩, hDt⟩ := htA
  have hft' : (specializationGuard f).eval t ≠ 0 := hft
  refine ⟨eval_denom_coeff_ne_zero_of_eval_specializationGuard_ne_zero hft',
    natDegree_specialize_of_eval_specializationGuard_ne_zero hft',
    full_group_of_mem_hilbertSet hf (pb.natDegree_minpoly.trans pb.finrank.symm)
      (fun σ ↦ (hH σ).symm) (fun α ↦ (hP α).symm) (fun α ↦ pb.natDegree_minpoly ▸ hPdeg α) ht hft'
      (fun σ n hn ↦ hHt σ ⟨n, hn⟩) (fun α hα n hn ↦ hPt α hα ⟨n, hn⟩)
      (fun α hα β hβ hne ↦ hDt α hα β ⟨hβ, hne.symm⟩)⟩

end FullGroup

end RationalSpecialization

open RationalSpecialization

variable {K : Type*} [Field K]

/-- **Hilbert specialization preserves the Galois group.** Over a Hilbertian field `K`, for every
separable `f ∈ K(T)[Y]` there are infinitely many parameters `t ∈ K` at which every coefficient of
`f` is regular, the specialization `f(t, Y)` is separable of the same degree as `f`, and the Galois
group of `f(t, Y)` over `K` is isomorphic to the Galois group of `f` over `K(T)`. -/
theorem IsHilbertian.infinite_full_group (hK : IsHilbertian K) {f : (RatFunc K)[X]}
    (hf : f.Separable) :
    {t : K | (∀ n, (f.coeff n).denom.eval t ≠ 0) ∧ (specialize t f).natDegree = f.natDegree ∧
      (specialize t f).Separable ∧ Nonempty ((specialize t f).Gal ≃* f.Gal)}.Infinite := by
  obtain ⟨g, A, hg, hgs, hA, hsub⟩ := exists_hilbertSet_diff_subset_full_group hf
  have hH := hK.infinite_hilbertSet (s := {g}) (by simpa using ⟨hg, hgs⟩)
  rw [Finset.coe_singleton] at hH
  exact (hH.sdiff hA).mono hsub

end TauCeti
