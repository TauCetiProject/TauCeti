/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.DoubleHom
public import TauCeti.Algebra.Homology.LinearHomComplex.ShortComplex
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.Algebra.Homology.LinearHomComplex.Shift
import TauCeti.Algebra.Homology.LinearHomComplex.Zero
import Mathlib.Tactic.LinearCombination

/-!
# The signed evaluation into a bounded complex

Let `R` be a commutative ring and `M` a cochain complex of `R`-modules. The signed evaluation
`CochainComplex.linearHomComplexEval K M : K ⟶ Hom(Hom(K, M), M)` is the chain-level form of the
biduality map `K ⟶ RHom(RHom(K, ω), ω)` of the derived category. This file shows that it is a
quasi-isomorphism for every complex `K` of finite free modules as soon as `M` is bounded and the
homothety `R[0] ⟶ Hom(M, M)` (`TauCeti.linearHomComplexUnit`) is a quasi-isomorphism
(`CochainComplex.quasiIso_linearHomComplexEval_of_finite_free`). No
injectivity of the terms of `M` is needed. This is the computation behind Stacks, Lemma 47.15.3
(0A7D), biduality for a dualizing complex.

The proof follows Stacks:

* The signed evaluation commutes with shifts: under the identifications
  `Hom(K⟦n⟧, M) ≅ Hom(K, M)⟦-n⟧` and `Hom(Hom(K, M)⟦-n⟧, M) ≅ Hom(Hom(K, M), M)⟦n⟧`, the
  evaluation of `K⟦n⟧` is the shift of the evaluation of `K`, the four signs cancelling
  (`CochainComplex.quasiIso_linearHomComplexEval_shift_iff`). Since the evaluation of the tensor
  unit `R[0]` is the homothety (`CochainComplex.linearHomComplexEval_tensorUnit_comp`), the
  evaluation of `R` placed in any degree is a quasi-isomorphism
  (`CochainComplex.quasiIso_linearHomComplexEval_singleFunctor_self`).
* By naturality, the evaluations of a short complex which is split in each degree form a morphism
  of short exact sequences, using `CategoryTheory.ShortComplex.shortExact_linearHomComplex` twice,
  so the evaluation of the middle term is a quasi-isomorphism when those of the outer terms are
  (`CochainComplex.quasiIso_linearHomComplexEval_of_splitting`). This passes from `R` to finite
  free modules in a single degree
  (`CochainComplex.quasiIso_linearHomComplexEval_singleFunctor_of_free`) and, splitting off the
  top term, to bounded complexes of finite free modules
  (`CochainComplex.quasiIso_linearHomComplexEval_of_bounded`).
* Fix a degree `m` and let `M` lie in degrees `[a, b]`. A cochain of degree `j` from `Hom(K, M)`
  into `M` only sees the terms of `Hom(K, M)` in degrees `[a - j, b - j]`, and a cochain of
  degree `q` from `K` into `M` only sees the terms of `K` in degrees `[a - q, b - q]`
  (`TauCeti.isIso_linearHomComplexPrecomp_f`). So for `j` within `1` of `m`, only the terms of
  `K` in a bounded window of degrees around `m` contribute. Replacing `K` first by its brutal
  truncation `σ^{≤ n} K` for `n` large, and then that by `σ^{≥ k} σ^{≤ n} K` for `k` small,
  which is bounded, changes neither the cohomology of `K` in degree `m` nor the double Hom
  complex in degrees `m - 1, m, m + 1`.

## References

* [Stacks Project, Lemma 47.15.3 (0A7D)](https://stacks.math.columbia.edu/tag/0A7D).
-/

public section

noncomputable section

open CategoryTheory Limits CochainComplex.HomComplex

universe v

namespace CochainComplex

open TauCeti

variable {R : Type v} [CommRing R]

/-- **Two out of three for the signed evaluation.** Let `X₁ ⟶ X₂ ⟶ X₃` be a short complex of
cochain complexes of modules which is split in each degree. If the signed evaluations
`Xᵢ ⟶ Hom(Hom(Xᵢ, M), M)` are quasi-isomorphisms for `i = 1` and `i = 3`, so is the one for
`i = 2`: by naturality they form a morphism of short exact sequences. -/
theorem quasiIso_linearHomComplexEval_of_splitting
    (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval _ (.up ℤ) i)).Splitting)
    (M : CochainComplex (ModuleCat.{v} R) ℤ) (h₁ : QuasiIso (linearHomComplexEval S.X₁ M))
    (h₃ : QuasiIso (linearHomComplexEval S.X₃ M)) :
    QuasiIso (linearHomComplexEval S.X₂ M) := by
  let φ : S ⟶ (S.linearHomComplex R M).linearHomComplex R M :=
    { τ₁ := linearHomComplexEval S.X₁ M
      τ₂ := linearHomComplexEval S.X₂ M
      τ₃ := linearHomComplexEval S.X₃ M
      comm₁₂ := (linearHomComplexEval_naturality S.f).symm
      comm₂₃ := (linearHomComplexEval_naturality S.g).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ (σ i).shortExact)
    ((S.linearHomComplex R M).shortExact_linearHomComplex (S.linearHomComplexSplitting σ M) M) h₁ h₃

section Shift

variable (Y M : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The identification `Hom(Y⟦a⟧, M) ≅ Hom(Y, M)⟦b⟧` for `a + b = 0`. It is
`TauCeti.linearHomComplexLeftShiftIso` with the shift `-a` of its target written as `b`, which
for `a = -n` avoids the shift `-(-n)`. -/
private def leftShiftIso (a b : ℤ) (h : a + b = 0) :
    linearHomComplex R (Y⟦a⟧) M ≅ (linearHomComplex R Y M)⟦b⟧ :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Cochain.leftShiftLinearEquiv R Y M (n + b) a n (by omega)).toModuleIso)
    (by
      rintro n m rfl
      ext γ
      dsimp only [LinearEquiv.toModuleIso]
      obtain rfl : b = -a := by omega
      simpa [Int.negOnePow_neg] using Cochain.δ_leftShift γ a n (n + 1) _ (n + 1 + -a) _)).symm

private lemma leftShiftIso_hom_f_apply (a b : ℤ) (h : a + b = 0) (n : ℤ)
    (γ : Cochain (Y⟦a⟧) M n) :
    (((leftShiftIso Y M a b h).hom.f n).hom γ : Cochain Y M (n + b)) =
      γ.leftUnshift (n + b) (by omega) :=
  rfl

variable {Y M} in
/-- Transport of cochains along an equality of degrees does not change their components. -/
private lemma linearHomComplex_XIsoOfEq_inv_apply_v {i j : ℤ} (h : i = j)
    (γ : Cochain Y M j) (c d : ℤ) (hcd : c + i = d) :
    ((((linearHomComplex R Y M).XIsoOfEq h).inv.hom γ : Cochain Y M i)).v c d hcd =
      γ.v c d (by omega) := by
  subst h
  rfl

variable {Y M}

/-- **The signed evaluation commutes with shifts.** Under the identifications
`Hom(K⟦n⟧, M) ≅ Hom(K, M)⟦-n⟧` and `Hom(Hom(K, M)⟦-n⟧, M) ≅ Hom(Hom(K, M), M)⟦n⟧`, the signed
evaluation of `K⟦n⟧` is the shift of the signed evaluation of `K`: the signs of the two
identifications and of the two evaluations cancel. -/
private lemma linearHomComplexEval_shift (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    linearHomComplexEval (K⟦n⟧) M ≫
        linearHomComplexPrecomp R (linearHomComplexLeftShiftIso R K M n).inv M ≫
          (leftShiftIso (linearHomComplex R K M) M (-n) n (by omega)).hom =
      (linearHomComplexEval K M)⟦n⟧' := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Cochain.ext _ _ fun a b hab ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change a + (p + n) = b at hab
  rw [leftShiftIso_hom_f_apply, Cochain.leftUnshift_v _ _ _ _ _ _ (a + n) (by omega),
    linearHomComplexPrecomp_f_apply_v]
  simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [CochainComplex.shiftFunctor_map_f']
  -- The value lemma is stated on the cochain modules, which are the objects of the Hom complex
  -- only after unfolding `linearHomComplex_X`.
  erw [linearHomComplexEval_f_apply_v_apply hab, linearHomComplexEval_f_apply_v_apply (by omega)]
  erw [linearHomComplexLeftShiftIso_inv_f_apply]
  rw [Cochain.leftShift_v _ n (a + n) _ p b _ (p + n) (by omega)]
  simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  erw [linearHomComplex_XIsoOfEq_inv_apply_v]
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  rw [smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.negOnePow_add]
  -- The exponents differ by `2 n²`, using `-n (-n - 1) = n (n - 1) + 2 n` and that
  -- `n (n - 1)` is even.
  have h₁ : -n * (-n - 1) = n * (n - 1) + n * 2 := by ring
  have h₂ : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd
  rw [(Int.negOnePow_eq_iff _ ((p + n) * a)).2 ⟨n * n, by
    rw [h₁, Int.add_mul_ediv_right _ _ two_ne_zero]
    linear_combination h₂⟩]
  rfl

/-- The signed evaluation of `K⟦n⟧` is a quasi-isomorphism exactly when that of `K` is. -/
theorem quasiIso_linearHomComplexEval_shift_iff (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    QuasiIso (linearHomComplexEval (K⟦n⟧) M) ↔ QuasiIso (linearHomComplexEval K M) := by
  rw [← quasiIso_iff_comp_right _ (linearHomComplexPrecomp R
      (linearHomComplexLeftShiftIso R K M n).inv M ≫
        (leftShiftIso (linearHomComplex R K M) M (-n) n (by omega)).hom),
    linearHomComplexEval_shift, quasiIso_shift_iff]

end Shift

variable {M : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Whether the signed evaluation is a quasi-isomorphism does not change when the source is
replaced by an isomorphic complex. -/
theorem quasiIso_linearHomComplexEval_iff_of_iso {K K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : K ≅ K') : QuasiIso (linearHomComplexEval K M) ↔ QuasiIso (linearHomComplexEval K' M) := by
  rw [← quasiIso_iff_comp_left e.hom (linearHomComplexEval K' M), linearHomComplexEval_naturality,
    quasiIso_iff_comp_right]

/-- The signed evaluation of a zero complex is a quasi-isomorphism. -/
theorem quasiIso_linearHomComplexEval_of_isZero {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (hK : IsZero K) : QuasiIso (linearHomComplexEval K M) :=
  have : IsIso (linearHomComplexEval K M) := isIso_of_source_target_iso_zero _ hK.isoZero
    (isZero_linearHomComplex_of_isZero_left R
      (isZero_linearHomComplex_of_isZero_left R hK)).isoZero
  inferInstance

/-- The signed evaluation of `R` placed in degree `0` is a quasi-isomorphism exactly when the
homothety `R[0] ⟶ Hom(M, M)` is. -/
theorem quasiIso_linearHomComplexEval_singleFunctor_zero_iff :
    QuasiIso (linearHomComplexEval ((singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)) M) ↔
      QuasiIso (linearHomComplexUnit R M) := by
  rw [← linearHomComplexEval_tensorUnit_comp, quasiIso_iff_comp_right]
  -- The tensor unit is `R` placed in degree `0` by definition.
  exact quasiIso_linearHomComplexEval_iff_of_iso
    (eqToIso (by rw [HomologicalComplex.tensorUnit_eq_single]; rfl))

/-- If the homothety `R[0] ⟶ Hom(M, M)` is a quasi-isomorphism, the signed evaluation
`R[-n] ⟶ Hom(Hom(R[-n], M), M)` of `R` placed in any degree `n` is a quasi-isomorphism. -/
theorem quasiIso_linearHomComplexEval_singleFunctor_self (hM : QuasiIso (linearHomComplexUnit R M))
    (n : ℤ) : QuasiIso
      (linearHomComplexEval ((singleFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R R)) M) :=
  (quasiIso_linearHomComplexEval_iff_of_iso
    (((singleFunctors (ModuleCat.{v} R)).shiftIso (-n) n 0 (by omega)).app _)).1
    ((quasiIso_linearHomComplexEval_shift_iff _ (-n)).2
      (quasiIso_linearHomComplexEval_singleFunctor_zero_iff.2 hM))

/-- The split short exact sequence `R ⟶ R × N ⟶ N` of modules. -/
private def prodSplitting (N : Type v) [AddCommGroup N] [Module R N] :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl R R N))
      (ModuleCat.ofHom (LinearMap.snd R R N)) (by ext; rfl)).Splitting where
  r := ModuleCat.ofHom (LinearMap.fst R R N)
  s := ModuleCat.ofHom (LinearMap.inr R R N)
  f_r := by ext; rfl
  s_g := by ext; rfl
  id := by ext <;> simp

/-- If the homothety `R[0] ⟶ Hom(M, M)` is a quasi-isomorphism, the signed evaluation of a
finite free module placed in a single degree is a quasi-isomorphism. -/
theorem quasiIso_linearHomComplexEval_singleFunctor_of_free
    (hM : QuasiIso (linearHomComplexUnit R M)) (n : ℤ) (F : ModuleCat.{v} R) [Module.Free R F]
    [Module.Finite R F] :
    QuasiIso (linearHomComplexEval ((singleFunctor (ModuleCat.{v} R) n).obj F) M) := by
  suffices h : ∀ r : ℕ, QuasiIso (linearHomComplexEval
      ((singleFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R (Fin r → R))) M) from
    (quasiIso_linearHomComplexEval_iff_of_iso ((singleFunctor _ n).mapIso
      ((Module.Free.chooseBasis R F).equivFun.trans (LinearEquiv.funCongrLeft R R
        (Fintype.equivFin _).symm)).toModuleIso)).2 (h _)
  intro r
  induction r with
  | zero =>
    exact quasiIso_linearHomComplexEval_of_isZero
      (Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _))
  | succ r ih =>
    let S := ShortComplex.mk (ModuleCat.ofHom (LinearMap.inl R R (Fin r → R)))
      (ModuleCat.ofHom (LinearMap.snd R R (Fin r → R))) (by ext; rfl)
    have := quasiIso_linearHomComplexEval_of_splitting (S.map (singleFunctor _ n))
      (fun i ↦ (prodSplitting (Fin r → R)).map (singleFunctor _ n ⋙ HomologicalComplex.eval _ _ i))
      M (quasiIso_linearHomComplexEval_singleFunctor_self hM n) ih
    exact (quasiIso_linearHomComplexEval_iff_of_iso ((singleFunctor _ n).mapIso
      (Fin.consLinearEquiv R fun _ : Fin (r + 1) ↦ R).toModuleIso)).1 this

/-- Being finite free is a property of the terms of a complex which brutal truncations keep. -/
private lemma free_finite_stupidTrunc_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) (.up ℤ)) (e : c.Embedding (.up ℤ)) [e.IsRelIff]
    (hK : ∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) (i : ℤ) :
    Module.Free R ((K.stupidTrunc e).X i) ∧ Module.Finite R ((K.stupidTrunc e).X i) :=
  K.prop_stupidTrunc_X e (fun X : ModuleCat.{v} R ↦ Module.Free R X ∧ Module.Finite R X)
    (fun e h ↦ have := h.1; have := h.2
      ⟨Module.Free.of_equiv e.toLinearEquiv, Module.Finite.equiv e.toLinearEquiv⟩)
    (fun _ hX ↦ have := ModuleCat.subsingleton_of_isZero hX; ⟨inferInstance, inferInstance⟩)
    (hK i)

/-- **Biduality for bounded finite free complexes.** If the homothety `R[0] ⟶ Hom(M, M)` is a
quasi-isomorphism, then for every bounded complex `K` of finite free modules the signed evaluation
`K ⟶ Hom(Hom(K, M), M)` is a quasi-isomorphism. This follows by induction on the length of `K`,
splitting off its top term. -/
theorem quasiIso_linearHomComplexEval_of_bounded (hM : QuasiIso (linearHomComplexUnit R M))
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (hK : CochainComplex.bounded _ K)
    (hterms : ∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) :
    QuasiIso (linearHomComplexEval K M) := by
  refine CochainComplex.bounded_induction
    (motive := fun K : CochainComplex (ModuleCat.{v} R) ℤ ↦
      (∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) → QuasiIso (linearHomComplexEval K M))
    (fun K hK _ ↦ quasiIso_linearHomComplexEval_of_isZero hK)
    (fun K b _ _ ih hterms ↦ ?_) K hK hterms
  have : Module.Free R (K.X (b + 1)) := (hterms (b + 1)).1
  have : Module.Finite R (K.X (b + 1)) := (hterms (b + 1)).2
  exact (quasiIso_linearHomComplexEval_iff_of_iso (eqToIso (K.topShortComplex_X₂ b))).1
    (quasiIso_linearHomComplexEval_of_splitting (K.topShortComplex b)
      (K.topShortComplexSplitting b) M
      ((quasiIso_linearHomComplexEval_iff_of_iso (eqToIso (K.topShortComplex_X₁ b))).2
        (quasiIso_linearHomComplexEval_singleFunctor_of_free hM (b + 1) (K.X (b + 1))))
      ((quasiIso_linearHomComplexEval_iff_of_iso (eqToIso (K.topShortComplex_X₃ b))).2
        (ih (free_finite_stupidTrunc_X K _ hterms))))

/-- Let `M` lie in degrees `[a, b]`. The double precomposition
`Hom(Hom(K, M), M) ⟶ Hom(Hom(K', M), M)` by a morphism `φ : K' ⟶ K` is bijective in degree `j` as
soon as `φ` is bijective in degrees `[a - b + j, b - a + j]`: a cochain of degree `j` from
`Hom(K, M)` into `M` only involves the terms of `Hom(K, M)` in degrees `q ∈ [a - j, b - j]`, and a
cochain of degree `q` from `K` into `M` only involves the terms of `K` in degrees
`[a - q, b - q]`. -/
private lemma isIso_linearHomComplexPrecomp_linearHomComplexPrecomp_f (a b : ℤ)
    [M.IsStrictlyGE a] [M.IsStrictlyLE b] {K K' : CochainComplex (ModuleCat.{v} R) ℤ}
    (φ : K' ⟶ K) (j : ℤ) (hφ : ∀ p, a - b + j ≤ p → p ≤ b - a + j → IsIso (φ.f p)) :
    IsIso ((linearHomComplexPrecomp R (linearHomComplexPrecomp R φ M) M).f j) :=
  have hM (i : ℤ) (hi : ¬ IsZero (M.X i)) : a ≤ i ∧ i ≤ b :=
    ⟨not_lt.1 fun h ↦ hi (M.isZero_of_isStrictlyGE a i h),
      not_lt.1 fun h ↦ hi (M.isZero_of_isStrictlyLE b i h)⟩
  isIso_linearHomComplexPrecomp_f R _ M j fun q hq ↦
    isIso_linearHomComplexPrecomp_f R _ M q fun p hp ↦ by
      have := hM _ hq
      have := hM _ hp
      exact hφ p (by omega) (by omega)

/-- The bounded above case of `CochainComplex.quasiIso_linearHomComplexEval_of_finite_free`. In
degree `m`, only the terms of `K` in degrees `≥ m - 1 - (b - a)` contribute to the double Hom
complex, where `M` lies in degrees `[a, b]`, so the brutal truncation of `K` in these degrees,
which is bounded, has the same evaluation in degree `m`. -/
private lemma quasiIso_linearHomComplexEval_of_isStrictlyLE
    (hM : QuasiIso (linearHomComplexUnit R M)) (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (c : ℤ) [K.IsStrictlyLE c]
    (hterms : ∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) :
    QuasiIso (linearHomComplexEval K M) := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let k := min (m - 2) (a - b + m - 2)
  let ι := K.ιStupidTrunc (ComplexShape.embeddingUpIntGE (k + 1))
  have hsq := congrArg (fun f ↦ HomologicalComplex.homologyMap f m)
    (linearHomComplexEval_naturality (M := M) ι)
  simp only [HomologicalComplex.homologyMap_comp] at hsq
  have : IsIso (HomologicalComplex.homologyMap ι m) :=
    K.isIso_homologyMap_ιStupidTruncGE k m (by omega)
  have : QuasiIso
      (linearHomComplexEval (K.stupidTrunc (ComplexShape.embeddingUpIntGE (k + 1))) M) :=
    quasiIso_linearHomComplexEval_of_bounded hM _
      ((CochainComplex.bounded_iff_exists_finset_isZero_X _ _).2 ⟨Finset.Icc (k + 1) c,
        fun i hi ↦ K.isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero (k + 1) c
          (fun p hp ↦ K.isZero_of_isStrictlyLE c p hp) (by simp at hi; omega)⟩)
      (free_finite_stupidTrunc_X K _ hterms)
  -- The double precomposition by `ι` is bijective in degrees `≥ m - 1`, since `ι` is bijective
  -- in degrees `≥ k + 1`.
  have hDD (j : ℤ) (hj : m - 1 ≤ j) :
      IsIso ((linearHomComplexPrecomp R (linearHomComplexPrecomp R ι M) M).f j) :=
    isIso_linearHomComplexPrecomp_linearHomComplexPrecomp_f a b ι j fun p hp _ ↦
      K.isIso_ιStupidTrunc_embeddingUpIntGE_f (k + 1) p (by omega)
  have := (quasiIsoAt_iff_isIso_homologyMap _ m).1
    (CochainComplex.quasiIsoAt_of_isIso_f _ m fun j hj _ ↦ hDD j hj)
  have : IsIso (HomologicalComplex.homologyMap ι m ≫
      HomologicalComplex.homologyMap (linearHomComplexEval K M) m) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap ι m) _

/-- **Biduality for complexes of finite free modules.** Let `M` be a bounded complex of modules
whose homothety `R[0] ⟶ Hom(M, M)` is a quasi-isomorphism. Then for every complex `K` of finite
free modules the signed evaluation `K ⟶ Hom(Hom(K, M), M)` is a quasi-isomorphism.

In degree `m`, only the terms of `K` in degrees `≤ m + 1 + (b - a)` contribute to the double Hom
complex, where `M` lies in degrees `[a, b]`, so the brutal truncation of `K` in these degrees,
which is bounded above, has the same evaluation in degree `m`. -/
theorem quasiIso_linearHomComplexEval_of_finite_free (hM : QuasiIso (linearHomComplexUnit R M))
    (a b : ℤ) [M.IsStrictlyGE a] [M.IsStrictlyLE b] (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (hterms : ∀ i, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) :
    QuasiIso (linearHomComplexEval K M) := by
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let n := max (m + 1) (b - a + m + 1)
  let π := K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)
  have hsq := congrArg (fun f ↦ HomologicalComplex.homologyMap f m)
    (linearHomComplexEval_naturality (M := M) π)
  simp only [HomologicalComplex.homologyMap_comp] at hsq
  have := (quasiIsoAt_iff_isIso_homologyMap π m).1 (K.quasiIsoAt_πStupidTruncLE n m (by omega))
  have : CochainComplex.IsStrictlyLE (K.stupidTrunc (ComplexShape.embeddingUpIntLE n)) n :=
    (isStrictlyLE_iff _ _).2 fun i hi ↦ K.isZero_stupidTrunc_embeddingUpIntLE_X n hi
  have : QuasiIso
      (linearHomComplexEval (K.stupidTrunc (ComplexShape.embeddingUpIntLE n)) M) :=
    quasiIso_linearHomComplexEval_of_isStrictlyLE hM a b _ n (free_finite_stupidTrunc_X K _ hterms)
  -- The double precomposition by `π` is bijective in degrees `≤ m + 1`, since `π` is bijective
  -- in degrees `≤ n`.
  have hDD (j : ℤ) (hj : j ≤ m + 1) :
      IsIso ((linearHomComplexPrecomp R (linearHomComplexPrecomp R π M) M).f j) :=
    isIso_linearHomComplexPrecomp_linearHomComplexPrecomp_f a b π j fun p _ hp ↦
      K.isIso_πStupidTrunc_f _ (i := (n - p).toNat) (by simp; omega)
  have := (quasiIsoAt_iff_isIso_homologyMap _ m).1
    (CochainComplex.quasiIsoAt_of_isIso_f _ m fun j _ hj ↦ hDD j hj)
  have : IsIso (HomologicalComplex.homologyMap (linearHomComplexEval K M) m ≫
      HomologicalComplex.homologyMap
        (linearHomComplexPrecomp R (linearHomComplexPrecomp R π M) M) m) := by
    rw [← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (HomologicalComplex.homologyMap (linearHomComplexPrecomp R (linearHomComplexPrecomp R π M) M) m)

end CochainComplex
