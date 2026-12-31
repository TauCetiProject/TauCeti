/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.OpenCell.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Polynomial.Contraction

/-!
# Root coordinates on the dynamic unipotent subgroups

Let `G` be an affine group of finite type over a commutative ring `R`, whose cotangent space at the
identity is projective, with a split maximal torus `T` and a system of root groups `x_i : 𝔾ₐ → G`.
Let `ψ` be a cocharacter of `T`, and let `U(ψ)` be the closed subgroup of the points `g` such that
`ψ(t) g ψ(t)⁻¹` tends to the identity when `t` tends to `0`. This file proves that the product map

```text
𝔸ⁿ → U(ψ),  (a_1, …, a_n) ↦ x_{e_1}(a_1) ⋯ x_{e_n}(a_n)
```

is an isomorphism of schemes over `R`, where `e_1, …, e_n` are the indices of the roots that pair
positively with `ψ`, each listed once, **in any order**. In particular `U(ψ)` is an affine space
over `R`. The group `G` is not assumed to be flat, smooth, connected or reductive, and the root
datum is not assumed to be reduced.

The proof uses no commutator relations. Conjugation by `ψ` contracts both sides to the origin, and
it multiplies the coordinate `a_k` by a positive power of `t`. The linear part of the product map is
an isomorphism, because `Lie U(ψ)` is the direct sum of the root spaces of the positive roots. The
statement follows from Nakayama's lemma for a contraction
(`TauCeti.RingTheory.Polynomial.Contraction`).

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootProdCoordinateMap_surjective`: for distinct roots that
  pair positively with `ψ`, the product map is a closed immersion.
* `TauCeti.SplitMaximalTorus.RootGroups.ker_rootProdCoordinateMap`: if all positive roots occur,
  its image is `U(ψ)`.
* `TauCeti.SplitMaximalTorus.RootGroups.unipotentAlgEquiv`: the resulting isomorphism of `U(ψ)` with
  affine space, on coordinate rings.
* `TauCeti.SplitMaximalTorus.RootGroups.mem_unipotent_iff_exists_rootProd` and
  `TauCeti.SplitMaximalTorus.RootGroups.rootProd_injective`: every point of `U(ψ)`, with values in
  any `R`-algebra, is an ordered product of root group points in a unique way.

## References

* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 5.5.1 (products
  of root groups in any order).
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1 and §3.3.
-/

public section

open TauCeti.Cocharacter WithConv

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {A : Type*} [CommRing A] [Algebra R A] {n : ℕ} {e : Fin n → ι}
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}

/-! ### Rescaling of the coordinates -/

section Rescale

variable (R) in
/-- The substitution `X_k ↦ t ^ (w k) X_k` in a polynomial ring, with `t` a new variable. -/
private noncomputable def rescale (w : Fin n → ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.aeval fun k ↦ Polynomial.X ^ w k * Polynomial.C (MvPolynomial.X k)

private theorem coeff_zero_rescale {w : Fin n → ℕ} (hw : ∀ k, 0 ≠ w k)
    (p : MvPolynomial (Fin n) R) :
    (rescale R w p).coeff 0 = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  have : Polynomial.constantCoeff.comp (rescale R w).toRingHom =
      MvPolynomial.C.comp MvPolynomial.constantCoeff := by
    ext k : 2
    · simp [rescale]
    · simp [rescale, hw k]
  exact congr($this p)

private theorem eval_one_rescale (w : Fin n → ℕ) (p : MvPolynomial (Fin n) R) :
    (rescale R w p).eval 1 = p := by
  have : (Polynomial.evalRingHom 1).comp (rescale R w).toRingHom = .id _ := by
    ext k <;> simp [rescale]
  exact congr($this p)

/-- Conjugating an ordered product of root group points by the cocharacter of `ψ` rescales its
coordinates. -/
private theorem ofPolyPoint_rootProd {w : Fin n → ℕ}
    (hw : ∀ k, DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ = w k) (a : Fin n → A) :
    ofPolyPoint A (D.rootProd e fun k ↦ Polynomial.X ^ w k * Polynomial.C (a k)) =
      conjugate A (T.coordinateMap.hom.cocharacter ψ) (D.rootProd e a) := by
  rw [ofPolyPoint_def, mapValue_rootProd, rootProd_def, rootProd_def, map_list_prod, List.map_ofFn]
  congr 2
  funext k
  simp only [Function.comp_apply]
  rw [conjugate_rootPoints, hw]
  simp

/-- The product map intertwines the coefficients of conjugation by the cocharacter of `ψ` with the
coefficients of the rescaling of the coordinates. -/
private theorem coeff_rescale_rootProdCoordinateMap {w : Fin n → ℕ}
    (hw : ∀ k, DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ = w k) (h : H) (m : ℕ) :
    (rescale R w (D.rootProdCoordinateMap e h)).coeff m = D.rootProdCoordinateMap e
      ((conjugationAlgHom (T.coordinateMap.hom.cocharacter ψ) h).coeff m) := by
  have h₁ := D.toConv_comp_rootProdCoordinateMap e (rescale R w)
  simp only [rescale, Function.comp_def, MvPolynomial.aeval_X] at h₁
  have h₂ := D.ofPolyPoint_rootProd hw (MvPolynomial.X (R := R))
  rw [← h₁] at h₂
  have h₃ := congr((($h₂).ofConv h).coeff (m : ℤ))
  rwa [coeff_conjugate, ofPolyPoint_apply, ofConv_toConv, AlgHom.comp_apply, ofConv_toConv,
    AlgHom.restrictScalars_apply, Polynomial.coe_toLaurentAlg,
    LaurentPolynomial.coeff_toLaurent_natCast, AlgHom.comp_apply,
    ← toConv_rootProdCoordinateMap] at h₃

end Rescale

/-! ### The product map into the unipotent subgroup -/

/-- Products of points of root groups whose roots pair positively with `ψ` lie in `U(ψ)`. -/
theorem rootProd_mem_unipotent
    (he : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ) (a : Fin n → A) :
    D.rootProd e a ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ) := by
  have hw k := (Int.toNat_of_nonneg (he k).le).symm
  have h := D.ofPolyPoint_rootProd hw a
  refine mem_unipotent_iff.mpr ⟨mem_parabolic_of_eq h, ?_⟩
  rw [limit_apply, extend_unique h, evalZeroPoint_apply, ← AlgHom.mapValue_apply, mapValue_rootProd]
  convert D.rootProd_zero e
  funext k
  have : (DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ).toNat ≠ 0 := by
    have := he k
    lia
  simp [this]

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **Products of root groups are closed immersions.** If the roots `α_{e k}` are distinct and pair
positively with a cocharacter of `T`, then the product map `(a_k) ↦ x_{e 0}(a_0) x_{e 1}(a_1) ⋯` is
a closed immersion from affine space to `G`. -/
theorem rootProdCoordinateMap_surjective (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ) :
    Function.Surjective (D.rootProdCoordinateMap e) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℕ, ∀ k,
      DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ = w k :=
    ⟨_, fun k ↦ (Int.toNat_of_nonneg (hpos k).le).symm⟩
  have hw₀ k : 0 ≠ w k := by
    have := hpos k
    rw [hw] at this
    lia
  have hker : RingHom.ker (Polynomial.constantCoeff.comp (rescale R w).toRingHom) =
      MvPolynomial.idealOfVars (Fin n) R := by
    rw [← MvPolynomial.ker_constantCoeff]
    ext p
    simp [RingHom.mem_ker, coeff_zero_rescale hw₀]
  have htop := Subring.eq_top_of_coeff_mem_of_eval_one_eq (rescale R w).toRingHom
    (eval_one_rescale w) (S := (D.rootProdCoordinateMap e).range.toSubring) ?_ fun p ↦ ?_
  · exact fun p ↦ (htop ▸ Subring.mem_top p : p ∈ (D.rootProdCoordinateMap e).range.toSubring)
  · rintro _ ⟨h, rfl⟩ m
    exact ⟨((conjugationAlgHom (T.coordinateMap.hom.cocharacter ψ) h).coeff m : H),
      (D.coeff_rescale_rootProdCoordinateMap hw h m).symm⟩
  -- Functions dual to the root vectors have pullbacks with linear parts `X_0, X_1, …`.
  choose h hh using D.exists_forall_coeff_one_rootHom_eq_single
  have hmem (c : R) := (D.rootProdCoordinateMap e).range.algebraMap_mem c
  refine ⟨algebraMap R _ (MvPolynomial.constantCoeff p) + ∑ k, p.coeff (.single k 1) •
    (D.rootProdCoordinateMap e (h (e k)) - algebraMap R _ (Coalgebra.counit (R := R) (h (e k)))),
    add_mem (hmem _) (sum_mem fun k _ ↦ (D.rootProdCoordinateMap e).range.smul_mem
      (sub_mem ⟨_, rfl⟩ (hmem _)) _), ?_⟩
  rw [hker, MvPolynomial.mem_pow_idealOfVars_iff']
  intro x hx
  obtain hx | hx : x.degree = 0 ∨ x.degree = 1 := by lia
  · rw [Finsupp.degree_eq_zero_iff] at hx
    subst hx
    simp [← MvPolynomial.constantCoeff_eq]
  · obtain ⟨l, rfl⟩ : ∃ l, .single l 1 = x := Finsupp.range_single_one.ge hx
    simp [D.coeff_single_rootProdCoordinateMap, hh, Pi.single_apply, he.eq_iff,
      MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]

/-- If all root vectors `X_i` with `⟨α_i, ψ⟩ > 0` vanish at a function on `G`, then every tangent
vector vanishes at its components of positive weight for conjugation by the cocharacter of `ψ`. -/
private theorem cotangentMap_coeff_conjugationAlgHom_eq_zero {h : H}
    (hX : ∀ i, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      AdditiveGroup.coeff R 1 ((D.rootHom i).hom h) = 0) {n : ℤ} (hn : 0 < n) :
    Bialgebra.cotangentMap R H
      ((conjugationAlgHom (T.coordinateMap.hom.cocharacter ψ) h).coeff n) = 0 := by
  set l := T.coordinateMap.hom.cocharacter ψ
  rw [← Module.forall_dual_apply_eq_zero_iff R]
  intro ξ
  have hξ : ξ ∈ ⨆ χ, Derivation.adjointWeightSpace T.coordinateMap.hom χ := by
    -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
    let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
    rw [(Derivation.isInternal_adjointWeightSpace T.coordinateMap.hom).submodule_iSup_eq_top]
    trivial
  induction hξ using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | mem χ ξ hξ =>
    have hl : ξ ∈ Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (.ofAdd (DiagonalizableGroup.pairing χ ψ)) := by
      rw [BialgHom.adjointWeightSpace_cocharacter]
      exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem rfl hξ)
    rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply,
      l.cotangentLinearEquiv_coeff_conjugationAlgHom_of_mem_adjointWeightSpace hl]
    split_ifs with hχ
    · rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply]
      by_cases hw : χ ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom
      · obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hw
        obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
        rw [show ξ = D.rootSpaceEquiv i c by rw [hc], D.rootSpaceEquiv_apply_cotangentMap,
          hX i (hχ ▸ hn), zero_smul]
      · have h₁ : χ ≠ 1 := by
          rintro rfl
          simp [hn.ne'] at hχ
        have h₂ : Derivation.adjointWeightSpace T.coordinateMap.hom χ = ⊥ := by
          simpa [Derivation.mem_nontrivialAdjointWeights, h₁] using hw
        rw [h₂, Submodule.mem_bot] at hξ
        rw [hξ, LinearMap.zero_apply]
    · exact map_zero _

/-- A function on `G` that vanishes at the identity, and at which all root vectors `X_i` with
`⟨α_i, ψ⟩ > 0` vanish, vanishes on `U(ψ)` to second order at the identity. -/
theorem mem_unipotentDefiningHopfIdeal_sup_sq_of_forall_coeff_one_eq_zero {h : H}
    (h₀ : Coalgebra.counit (R := R) h = 0)
    (hX : ∀ i, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ →
      AdditiveGroup.coeff R 1 ((D.rootHom i).hom h) = 0) :
    h ∈ (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal ⊔
      Bialgebra.AugmentationIdeal R H ^ 2 := by
  set l := T.coordinateMap.hom.cocharacter ψ
  rw [← sum_coeff_conjugationAlgHom l h]
  refine sum_mem fun n _ ↦ ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact Ideal.mem_sup_left (BialgHom.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l
      (coeff_conjugationAlgHom_mem_parabolicDefiningHopfIdeal l h hn))
  · have := BialgHom.coeff_conjugationAlgHom_sub_counit_mem_unipotentDefiningHopfIdeal l h
    rw [h₀, map_zero (algebraMap R H), sub_zero] at this
    exact Ideal.mem_sup_left this
  refine Ideal.mem_sup_right ?_
  have hc : Coalgebra.counit (R := R) ((conjugationAlgHom l h).coeff n) = 0 := by
    simp [hn.ne']
  rw [← Ideal.toCotangent_eq_zero _ ⟨_, hc⟩, ← Bialgebra.cotangentMap_augmentation]
  exact D.cotangentMap_coeff_conjugationAlgHom_eq_zero hX hn

/-- **The unipotent subgroup of a cocharacter is the product of its root groups, in any order.** If
`e` lists the roots that pair positively with `ψ`, each once, then the scheme-theoretic image of the
product map `(a_k) ↦ x_{e 0}(a_0) x_{e 1}(a_1) ⋯` is `U(ψ)`. -/
theorem ker_rootProdCoordinateMap
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ}) :
    RingHom.ker (D.rootProdCoordinateMap e : H →+* MvPolynomial (Fin n) R) =
      (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal := by
  set l := T.coordinateMap.hom.cocharacter ψ
  set U := l.unipotentDefiningHopfIdeal
  have hpos k := he.mapsTo (Set.mem_univ k)
  have hle : U.toIdeal ≤
      RingHom.ker (D.rootProdCoordinateMap e : H →+* MvPolynomial (Fin n) R) := by
    refine (l.mem_unipotent_iff_toIdeal_le_ker _).mp ?_
    rw [toConv_rootProdCoordinateMap]
    exact D.rootProd_mem_unipotent hpos MvPolynomial.X
  -- It is enough that the restriction `φ` of the coordinate map to `U(ψ)` is injective.
  let φ : H ⧸ U.toIdeal →ₐ[R] MvPolynomial (Fin n) R :=
    Ideal.Quotient.liftₐ _ (D.rootProdCoordinateMap e) hle
  -- This is the computation rule of the lift, and the two hypotheses `hh`, `hz` below are the
  -- memberships in the kernels of `φ` and of the counit, written out.
  have hφ (h : H) : φ (Ideal.Quotient.mk _ h) = D.rootProdCoordinateMap e h := rfl
  suffices Function.Injective φ from le_antisymm (fun h hh ↦ Ideal.Quotient.eq_zero_iff_mem.mp <|
    this (((hφ h).trans hh).trans (map_zero φ).symm)) hle
  have hsurj : Function.Surjective φ := .of_comp (g := Ideal.Quotient.mk U.toIdeal)
    (D.rootProdCoordinateMap_surjective (Set.injOn_univ.mp he.injOn) hpos)
  choose s hs using hsurj
  have hsφ : φ.comp (MvPolynomial.aeval fun k ↦ s (MvPolynomial.X k)) = .id R _ := by
    ext k : 1
    simp [hs]
  obtain ⟨γ, hγ₁, hγ₀⟩ := exists_algHom_polynomial_of_isCocharacterStable (l := l) le_rfl
    HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal
  refine RingHom.injective_of_ker_le_sq_of_eval_one_eq γ.toRingHom hγ₁ φ.toRingHom
    (MvPolynomial.aeval fun k ↦ s (MvPolynomial.X k)).toRingHom (fun p ↦ congr($hsφ p)) ?_
  intro a ha
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hh : D.rootProdCoordinateMap e h = 0 := ha
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp <|
    D.mem_unipotentDefiningHopfIdeal_sup_sq_of_forall_coeff_one_eq_zero (ψ := ψ) (h := h)
      (by rw [← D.constantCoeff_rootProdCoordinateMap (e := e), hh, map_zero]) fun i hi ↦ by
        obtain ⟨k, -, rfl⟩ := he.surjOn hi
        rw [← coeff_single_rootProdCoordinateMap, hh, AddMonoidAlgebra.coeff_zero, zero_apply]
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_add]
  refine Ideal.le_comap_pow (Ideal.Quotient.mk U.toIdeal) 2
    (Ideal.pow_right_mono (fun z hz ↦ ?_) 2 hy)
  have hz : Coalgebra.counit (R := R) (Ideal.Quotient.mk U.toIdeal z) = 0 := hz
  refine (hγ₀ _).trans ?_
  rw [hz, map_zero]

/-- **Root coordinates on `U(ψ)`.** If `e` lists the roots that pair positively with `ψ`, each once,
then the product of the root groups in the order `e` identifies the coordinate ring of `U(ψ)` with
the polynomial ring `R[X_0, …, X_{n-1}]`. -/
noncomputable def unipotentAlgEquiv
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ}) :
    (H ⧸ (T.coordinateMap.hom.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal) ≃ₐ[R]
      MvPolynomial (Fin n) R :=
  (Ideal.quotientEquivAlgOfEq R (D.ker_rootProdCoordinateMap he).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (D.rootProdCoordinateMap_surjective
      (Set.injOn_univ.mp he.injOn) fun k ↦ he.mapsTo (Set.mem_univ k)))

/-- The root coordinates of the restriction to `U(ψ)` of a function on `G`. -/
@[simp]
theorem unipotentAlgEquiv_mk
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ})
    (h : H) :
    D.unipotentAlgEquiv he (Ideal.Quotient.mk _ h) = D.rootProdCoordinateMap e h := (rfl)

/-- **The factors of a product of root groups are unique.** If the roots `α_{e k}` are distinct and
pair positively with a cocharacter of `T`, then the product `x_{e 0}(a_0) x_{e 1}(a_1) ⋯` determines
the parameters `a_k`. -/
theorem rootProd_injective (he : Function.Injective e)
    (hpos : ∀ k, 0 < DiagonalizableGroup.pairing (.ofAdd (P.root (e k))) ψ) :
    Function.Injective (D.rootProd e (A := A)) := by
  intro a b hab
  have h : (MvPolynomial.aeval a).comp (D.rootProdCoordinateMap e) =
      (MvPolynomial.aeval b).comp (D.rootProdCoordinateMap e) := by
    apply toConv_injective
    simpa [toConv_comp_rootProdCoordinateMap, Function.comp_def] using hab
  have h := (AlgHom.cancel_right (D.rootProdCoordinateMap_surjective he hpos)).mp h
  funext k
  simpa using congr($h (.X k))

/-- **The points of `U(ψ)` are the products of root group points, in any order.** Here `e` lists the
roots that pair positively with `ψ`, each once. By `rootProd_injective` the parameters are
unique. -/
theorem mem_unipotent_iff_exists_rootProd
    (he : Set.BijOn e .univ {i | 0 < DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ})
    {g : WithConv (H →ₐ[R] A)} :
    g ∈ unipotent A (T.coordinateMap.hom.cocharacter ψ) ↔ ∃ a, D.rootProd e a = g := by
  constructor
  · intro hg
    let φ := (Ideal.Quotient.liftₐ _ g.ofConv
      ((BialgHom.mem_unipotent_iff_toIdeal_le_ker _ _).mp hg)).comp
        (D.unipotentAlgEquiv he).symm.toAlgHom
    refine ⟨φ ∘ MvPolynomial.X, ?_⟩
    rw [← toConv_comp_rootProdCoordinateMap]
    apply ofConv_injective
    ext h
    rw [ofConv_toConv, AlgHom.comp_apply, ← D.unipotentAlgEquiv_mk he, AlgHom.comp_apply]
    exact congrArg _ ((D.unipotentAlgEquiv he).symm_apply_apply _)
  · rintro ⟨a, rfl⟩
    exact D.rootProd_mem_unipotent (fun k ↦ he.mapsTo (Set.mem_univ k)) a

end TauCeti.SplitMaximalTorus.RootGroups
