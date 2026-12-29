/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Stably
import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Category.ModuleCat.StablyFree
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Truncation
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Finitely generated projective models of bounded width

Let `K` be a bounded chain complex of finitely generated projective modules over a ring `R`, and
let `k` and `l` be integers. Then `K` is homotopy equivalent to a complex
`0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely generated projective modules if and only if `K` is exact in
degrees `< k` and the dual complex `Hom(K, R)` is exact in degrees `> l`. The ring need not be
commutative, and `k ≤ l` is not needed: for `l < k` both conditions say that `K` is contractible.
One-sidedly, `K` is exact in degrees `< k` if and only if it is homotopy equivalent to a bounded
complex of finitely generated projective modules which vanishes in degrees `< k`.

For the upper end, exactness of `Hom(K, R)` in degree `j` says that every linear form on `Kⱼ` killed
by the differential from `Kⱼ₊₁` factors through the differential to `Kⱼ₋₁`. So if the cokernel `Qⱼ`
of `Kⱼ₊₁ ⟶ Kⱼ` is finitely generated projective, every linear form on `Qⱼ` extends along the induced
map `Qⱼ ⟶ Kⱼ₋₁`, which therefore has a left inverse
(`LinearMap.exists_leftInverse_of_surjective_comp`). Hence `K` is exact in degree `j`, and `Qⱼ₋₁`
is a direct summand of `Kⱼ₋₁`. By descending induction from the top of `K`, the complex `K` is
exact in degrees `> l` and `Qₗ` is finitely generated projective
(`ChainComplex.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj`), so both ends
can be cut off by `ChainComplex.exists_homotopyEquiv_prop_of_exactAt`.

The truncations keep the terms of `K` away from the cuts and put the cycles `Zₖ` and the opcycles
`Qₗ` at the cuts, which are built from the terms of `K` by split short exact sequences. So the same
criterion holds for models with terms in any class of modules `P` closed under isomorphisms and
under cancellation of summands, if the terms of `K` are finitely generated projective modules in
`P`. Besides the finitely generated projective modules, this applies to the finitely generated
stably free modules and, for a class `𝒞` of finitely generated projective modules closed under
binary products, to the modules `M` stably in `𝒞`, that is, with `M ⊞ N ≅ N'` for some `N` and `N'`
in `𝒞`. The terms of the model cannot be chosen in `𝒞` in general.

## Main results

* `ChainComplex.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj`: a complex
  bounded above, with finitely generated projective terms in degrees `≥ l`, whose dual is exact in
  degrees `> l` is exact in degrees `> l`, and its opcycles in degree `l` are finitely generated
  projective.
* `ChainComplex.exists_homotopyEquiv_prop_iff`: a bounded complex of finitely generated projective
  modules in a class `P` closed under isomorphisms and cancellation is homotopy equivalent to a
  complex of modules in `P` concentrated in degrees `[k, l]` if and only if it is exact in degrees
  `< k` and its dual is exact in degrees `> l`.
* `ChainComplex.exists_homotopyEquiv_finite_projective_iff`,
  `ChainComplex.exists_homotopyEquiv_finite_isStablyFree_iff` and
  `ChainComplex.exists_homotopyEquiv_stably_iff`: the cases of finitely generated projective
  modules, of finitely generated stably free modules and of the modules stably in a class `𝒞`.
* `ChainComplex.exists_homotopyEquiv_finite_projective_iff_exactAt_lt` and
  `ChainComplex.exists_homotopyEquiv_finite_isStablyFree_iff_exactAt_lt`: the one-sided criteria for
  models vanishing in degrees `< k`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, Lemma 1.1.6 and Remarks 1.1.7–1.1.8.
* @sqrt-of-2, [Tau Ceti PR #44576](https://github.com/TauCetiProject/TauCeti/pull/44576): the
  one-sided statement is adapted from it.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- If the opcycles `Qⱼ` of `K` are finitely generated projective and `Hom(K, R)` is exact in
degree `j`, then the map `Qⱼ ⟶ Kⱼ₋₁` induced by the differential is a split monomorphism. -/
private lemma isSplitMono_fromOpcycles (K : ChainComplex (ModuleCat.{u} R) ℤ) (j : ℤ)
    [Module.Finite R (K.opcycles j)] [Module.Projective R (K.opcycles j)]
    (hK : (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt j) :
    IsSplitMono (K.fromOpcycles j (j - 1)) := by
  rw [K.exactAt_linearYonedaObj_iff ℤ _ (sub_add_cancel j 1) rfl] at hK
  -- Every linear form on `Qⱼ` extends along `Qⱼ ⟶ Kⱼ₋₁`: it is a form on `Kⱼ` killed by the
  -- differential from `Kⱼ₊₁`, so it factors through the differential to `Kⱼ₋₁`.
  obtain ⟨g, hg⟩ := (K.fromOpcycles j (j - 1)).hom.exists_leftInverse_of_surjective_comp
    fun φ ↦ by
      let φ' : K.opcycles j ⟶ ModuleCat.of R R := ModuleCat.ofHom φ
      obtain ⟨ψ, hψ⟩ := hK (K.pOpcycles j ≫ φ') (by simp)
      rw [← K.p_fromOpcycles j (j - 1), Category.assoc, cancel_epi] at hψ
      -- `(f ≫ g).hom` is `g.hom ∘ₗ f.hom` and `φ'.hom` is `φ` by definition
      -- (`ModuleCat.hom_comp`, `ModuleCat.hom_ofHom`).
      exact ⟨ψ.hom, congrArg ModuleCat.Hom.hom hψ⟩
  exact ⟨⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩⟩

/-- One step of the descending induction: if the opcycles `Qⱼ` of `K` and the term `Kⱼ₋₁` are
finitely generated projective and `Hom(K, R)` is exact in degree `j`, then `K` is exact in degree
`j` and `Qⱼ₋₁` is finitely generated projective. -/
private lemma exactAt_and_finite_projective_opcycles_sub_one
    (K : ChainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) [Module.Finite R (K.opcycles j)]
    [Module.Projective R (K.opcycles j)] [Module.Finite R (K.X (j - 1))]
    [Module.Projective R (K.X (j - 1))]
    (hK : (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt j) :
    K.ExactAt j ∧ Module.Finite R (K.opcycles (j - 1)) ∧
      Module.Projective R (K.opcycles (j - 1)) := by
  have := K.isSplitMono_fromOpcycles j hK
  have hj : K.ExactAt j := by
    rw [exactAt_iff_isZero_homology]
    exact IsZero.of_mono_eq_zero (K.homologyι j)
      ((cancel_mono (K.fromOpcycles j (j - 1))).1 (by simp))
  have hS := K.shortExact_mk_fromOpcycles_pOpcycles j (j - 1) (by simp) hj
  -- The sequence `0 ⟶ Qⱼ ⟶ Kⱼ₋₁ ⟶ Qⱼ₋₁ ⟶ 0` splits, so `Qⱼ₋₁` is a retract of `Kⱼ₋₁`.
  let σ := ShortComplex.Splitting.ofExactOfRetraction _ hS.exact (retraction _)
    (IsSplitMono.id _) hS.epi_g
  let r : Retract (K.opcycles (j - 1)) (K.X (j - 1)) := ⟨σ.s, _, σ.s_g⟩
  exact ⟨hj, r.moduleFinite, r.moduleProjective⟩

/-- **The upper end from the dual.** Let `K` be a complex of modules which vanishes above `b` and
whose terms in degrees `≥ l` are finitely generated projective. If the dual complex `Hom(K, R)` is
exact in degrees `> l`, then `K` is exact in degrees `> l` and its opcycles `K.opcycles l`, the
cokernel of the differential into degree `l`, are finitely generated projective. -/
theorem exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj
    (K : ChainComplex (ModuleCat.{u} R) ℤ) {b : ℤ} (hb : ∀ i, b < i → IsZero (K.X i)) (l : ℤ)
    (hP : ∀ i, l ≤ i → Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (hK : ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i) :
    (∀ i, l < i → K.ExactAt i) ∧ Module.Finite R (K.opcycles l) ∧
      Module.Projective R (K.opcycles l) := by
  -- Descending induction on `j ≥ l`, starting from `max b l`, above which `K` vanishes.
  suffices ∀ j ≤ max b l, l ≤ j → (∀ i, j < i → K.ExactAt i) ∧
      Module.Finite R (K.opcycles j) ∧ Module.Projective R (K.opcycles j) from
    this l (le_max_right _ _) le_rfl
  intro j hj
  induction j, hj using Int.leInductionDown with
  | base =>
    intro _
    obtain ⟨_, _⟩ := hP (max b l) (le_max_right _ _)
    have := K.isIso_pOpcycles (max b l + 1) (max b l) (by simp)
      ((hb _ (by lia)).eq_of_src _ _)
    let r : Retract (K.opcycles (max b l)) (K.X (max b l)) := .ofIso (asIso (K.pOpcycles _)).symm
    exact ⟨fun i hi ↦ .of_isZero (hb i (by lia)), r.moduleFinite, r.moduleProjective⟩
  | pred j _ ih =>
    intro hl
    obtain ⟨hex, _, _⟩ := ih (by lia)
    obtain ⟨_, _⟩ := hP (j - 1) hl
    obtain ⟨hj', h⟩ := K.exactAt_and_finite_projective_opcycles_sub_one j (hK j (by lia))
    refine ⟨fun i hi ↦ ?_, h⟩
    obtain rfl | hi := (show j ≤ i by lia).eq_or_lt
    · exact hj'
    · exact hex i hi

/-- **Models of bounded width within a class.** Let `P` be a class of modules closed under
isomorphisms and under cancellation of summands. A bounded complex `K` of finitely generated
projective modules in `P` is homotopy equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of modules in
`P` if and only if `K` is exact in degrees `< k` and the dual complex `Hom(K, R)` is exact in
degrees `> l`. -/
theorem exists_homotopyEquiv_prop_iff (P : ObjectProperty (ModuleCat.{u} R))
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation]
    (K : ChainComplex (ModuleCat.{u} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) (hP : ∀ i, P (K.X i)) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, P (L.X i)) ∧ Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  constructor
  · rintro ⟨L, hL, -, ⟨e⟩⟩
    refine ⟨fun i hi ↦ (exactAt_iff_of_quasiIsoAt e.hom i).1 (.of_isZero (hL i (.inl hi))),
      fun i hi ↦ ?_⟩
    -- `Hom(-, R)` takes `e` to a homotopy equivalence of the duals, and the dual of `L` vanishes
    -- in degree `i` since `L` does.
    have h := exactAt_iff_of_quasiIsoAt (e.linearYonedaFunctorMap ℤ (ModuleCat.of R R)).hom i
    simp only [TauCeti.ChainComplex.linearYonedaFunctor_obj] at h
    refine h.2 (.of_isZero ?_)
    rw [linearYonedaObj_X]
    exact Functor.map_isZero _ (hL i (.inr hi)).op
  · rintro ⟨hk, hl⟩
    obtain ⟨hex, -, _⟩ := K.exactAt_gt_and_finite_projective_opcycles_of_exactAt_linearYonedaObj
      hb l (fun i _ ↦ ⟨inferInstance, inferInstance⟩) hl
    exact K.exists_homotopyEquiv_prop_of_exactAt P k l ha hb hk hex (fun _ _ ↦ inferInstance) hP

/-! ### Finitely generated projective models -/

/-- **Finitely generated projective models vanishing below `k`.** A bounded complex `K` of finitely
generated projective modules is exact in degrees `< k` if and only if it is homotopy equivalent to
a complex of finitely generated projective modules which vanishes in degrees `< k` and above the
upper bound `b` of `K`. -/
theorem exists_homotopyEquiv_finite_projective_iff_exactAt_lt
    (K : ChainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{v} R) ℤ, (∀ i, i < k ∨ b < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔ ∀ i < k, K.ExactAt i :=
  -- `TauCeti.finiteProjectiveModules` is the class of modules in the universe of `R` only.
  have : ObjectProperty.IsStableUnderRetracts
      fun M : ModuleCat.{v} R ↦ Module.Finite R M ∧ Module.Projective R M :=
    ⟨fun r ⟨_, _⟩ ↦ ⟨r.moduleFinite, r.moduleProjective⟩⟩
  K.exists_homotopyEquiv_prop_iff_exactAt_lt
    (fun M : ModuleCat.{v} R ↦ Module.Finite R M ∧ Module.Projective R M) ha hb k
    (fun _ _ ↦ inferInstance) fun _ ↦ ⟨inferInstance, inferInstance⟩

/-- **Finitely generated projective models of bounded width.** A bounded complex `K` of finitely
generated projective modules is homotopy equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely
generated projective modules if and only if `K` is exact in degrees `< k` and the dual complex
`Hom(K, R)` is exact in degrees `> l`. -/
theorem exists_homotopyEquiv_finite_projective_iff (K : ChainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] {a b : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  simpa only [TauCeti.finiteProjectiveModules_iff] using
    exists_homotopyEquiv_prop_iff (TauCeti.finiteProjectiveModules R) K ha hb k l
      fun _ ↦ TauCeti.finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩

/-! ### Stably free models

If the terms of `K` are finitely generated and stably free, for instance finitely generated free,
then the models can be chosen with finitely generated stably free terms, since the finitely
generated stably free modules are closed under cancellation. In general the terms cannot be made
free: if `P × Rⁿ ≃ Rᵐ` with `P` not free, the projection `Rᵐ ⟶ Rⁿ` placed in degrees `1` and `0` is
a complex of finitely generated free modules which is exact in degree `0`, and every model
concentrated in degree `1` has its homology `P` there.
-/

/-- **Finitely generated stably free models vanishing below `k`.** A bounded complex `K` of finitely
generated stably free modules is exact in degrees `< k` if and only if it is homotopy equivalent to
a complex of finitely generated stably free modules which vanishes in degrees `< k` and above the
upper bound `b` of `K`. -/
theorem exists_homotopyEquiv_finite_isStablyFree_iff_exactAt_lt
    (K : ChainComplex (ModuleCat.{v} R) ℤ) [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.IsStablyFree R (K.X i)] {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
    (hb : ∀ i, b < i → IsZero (K.X i)) (k : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{v} R) ℤ, (∀ i, i < k ∨ b < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.IsStablyFree R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔ ∀ i < k, K.ExactAt i := by
  simpa only [TauCeti.isStablyFreeFiniteModule_iff] using
    K.exists_homotopyEquiv_prop_iff_exactAt_lt (TauCeti.isStablyFreeFiniteModule.{v} R) ha hb k
      (fun _ _ ↦ inferInstance)
      fun _ ↦ TauCeti.isStablyFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩

/-- **Finitely generated stably free models of bounded width.** A bounded complex `K` of finitely
generated stably free modules, for instance of finitely generated free modules, is homotopy
equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely generated stably free modules if and
only if `K` is exact in degrees `< k` and the dual complex `Hom(K, R)` is exact in degrees `> l`. -/
theorem exists_homotopyEquiv_finite_isStablyFree_iff (K : ChainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.IsStablyFree R (K.X i)] {a b : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.IsStablyFree R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  simpa only [TauCeti.isStablyFreeFiniteModule_iff] using
    exists_homotopyEquiv_prop_iff (TauCeti.isStablyFreeFiniteModule.{u} R) K ha hb k l
      fun _ ↦ TauCeti.isStablyFreeFiniteModule_iff.2 ⟨inferInstance, inferInstance⟩

/-! ### Models with terms stably in a class

Let `𝒞` be a class of finitely generated projective modules which is closed under binary products.
If the terms of `K` are stably in `𝒞`, for instance in `𝒞`, then the models can be chosen with terms
stably in `𝒞`. The projective and the stably free models are the cases of all finitely generated
projective modules and of the finitely generated free modules
(`TauCeti.stably_isFreeFiniteModule`).
-/

/-- **Models of bounded width stably in a class.** Let `𝒞` be a class of finitely generated
projective modules closed under binary products, and let `K` be a bounded complex whose terms are
stably in `𝒞`, for instance in `𝒞`. Then `K` is homotopy equivalent to a complex
`0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` with terms stably in `𝒞` if and only if `K` is exact in degrees `< k` and the
dual complex `Hom(K, R)` is exact in degrees `> l`. -/
theorem exists_homotopyEquiv_stably_iff
    (𝒞 : ObjectProperty (ModuleCat.{u} R)) [𝒞.IsClosedUnderBinaryProducts]
    (h𝒞 : 𝒞 ≤ TauCeti.finiteProjectiveModules R)
    (K : ChainComplex (ModuleCat.{u} R) ℤ) (hK : ∀ i, 𝒞.stably (K.X i)) {a b : ℤ}
    (ha : ∀ i < a, IsZero (K.X i)) (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, 𝒞.stably (L.X i)) ∧ Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧
        ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i :=
  have h (i : ℤ) := TauCeti.finiteProjectiveModules_iff.1 (ObjectProperty.stably_le h𝒞 _ (hK i))
  have (i : ℤ) := (h i).1
  have (i : ℤ) := (h i).2
  exists_homotopyEquiv_prop_iff 𝒞.stably K ha hb k l hK

end ChainComplex
