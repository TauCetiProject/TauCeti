/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ChartAlgebra
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.Algebra.Cluster.Seed.Word

/-!
# Relabelling realized cluster seeds

An equivalence of coordinate labels and an equivalence of mutation directions relabel a
realized seed when they commute with the mutable-row embeddings. The chart keeps its values in
the same ambient algebra. Relabelling preserves exchange elements, admitted mutations,
reachability, and chart algebras with the corresponding choices of frozen inverses.

Simultaneous relabelling of classical seeds is the operation in Fomin–Zelevinsky,
*Cluster algebras IV: Coefficients*, Definition 4.1. The form and monomial transport use the
quantum seed conventions of Berenstein–Zelevinsky, *Quantum cluster algebras*, §4.4.
-/

public section

namespace TauCeti.Seed

open LinearMap

variable {I I' K K' : Type*} {row : K ↪ I} {row' : K' ↪ I'}
variable (eI : I ≃ I') (eK : K ≃ K')

/-- The inverse equivalences of a compatible relabelling also commute with the mutable-row
embeddings. -/
theorem symm_apply_row (hr : ∀ k, eI (row k) = row' (eK k)) (k' : K') :
    eI.symm (row' k') = row (eK.symm k') := by
  apply eI.injective
  simp [hr]

/-- A label belongs to the mutable rows if and only if its relabelled image does. -/
theorem apply_mem_range_row_iff (hr : ∀ k, eI (row k) = row' (eK k)) (i : I) :
    eI i ∈ Set.range row' ↔ i ∈ Set.range row := by
  have h : (row' ∘ eK : K → I') = eI ∘ row := funext fun k ↦ (hr k).symm
  rw [← eK.surjective.range_comp row', h, Set.range_comp]
  exact eI.injective.mem_set_image

variable (hr : ∀ k, eI (row k) = row' (eK k))

/-- The induced bijection between the frozen labels of two compatible mutable embeddings. -/
def frozenEquiv :
    {i : I // i ∉ Set.range row} ≃ {i : I' // i ∉ Set.range row'} :=
  eI.subtypeEquiv fun i ↦ not_congr (apply_mem_range_row_iff eI eK hr i).symm

@[simp]
theorem frozenEquiv_apply_val (j : {i : I // i ∉ Set.range row}) :
    (frozenEquiv eI eK hr j).val = eI j.val := (rfl)

/-- The inverse frozen-label bijection uses the inverse equivalences on rows and directions. -/
@[simp]
theorem frozenEquiv_symm :
    (frozenEquiv eI eK hr).symm =
      frozenEquiv eI.symm eK.symm (fun k ↦ by simp [Equiv.symm_apply_eq, hr]) :=
  (rfl)

/-- The identity relabelling induces the identity bijection on frozen labels. -/
@[simp]
theorem frozenEquiv_refl :
    frozenEquiv (Equiv.refl I) (Equiv.refl K) (fun _ ↦ rfl) =
      Equiv.refl {i : I // i ∉ Set.range row} :=
  Equiv.ext fun _ ↦ Subtype.ext rfl

/-- Composing two compatible relabellings composes the induced frozen-label bijections. -/
@[simp]
theorem frozenEquiv_trans {I'' K'' : Type*} {row'' : K'' ↪ I''}
    (fI : I' ≃ I'') (fK : K' ≃ K'') (hf : ∀ k, fI (row' k) = row'' (fK k)) :
    (frozenEquiv eI eK hr).trans (frozenEquiv fI fK hf) =
      frozenEquiv (eI.trans fI) (eK.trans fK) (fun k ↦ by simp [hr, hf]) :=
  (rfl)

/-- Applying successive frozen-label bijections is the same as applying their composite. -/
@[simp]
theorem frozenEquiv_frozenEquiv {I'' K'' : Type*} {row'' : K'' ↪ I''}
    (fI : I' ≃ I'') (fK : K' ≃ K'') (hf : ∀ k, fI (row' k) = row'' (fK k))
    (j : {i : I // i ∉ Set.range row}) :
    frozenEquiv fI fK hf (frozenEquiv eI eK hr j) =
      frozenEquiv (eI.trans fI) (eK.trans fK) (fun k ↦ by simp [hr, hf]) j :=
  (rfl)

include hr in
/-- Relabelling an exponent vector reads off its entry at a relabelled mutable row as the
original entry at the original row. -/
theorem domLCongr_apply_row (a : I →₀ ℤ) (k : K) :
    Finsupp.domLCongr (R := ℤ) eI a (row' (eK k)) = a (row k) := by
  rw [← hr, Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

/-- Relabelling an exponent vector pulls back the frozen inverse set of `chartExponents` along
`frozenEquiv`. -/
theorem domLCongr_mem_chartExponents_iff (S' : Set {i : I' // i ∉ Set.range row'})
    {a : I →₀ ℤ} :
    Finsupp.domLCongr (R := ℤ) eI a ∈ chartExponents row' S' ↔
      a ∈ chartExponents row (frozenEquiv eI eK hr ⁻¹' S') := by
  have happ (i : I) : Finsupp.domLCongr (R := ℤ) eI a (eI i) = a i := by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      Equiv.symm_apply_apply]
  rw [mem_chartExponents, mem_chartExponents]
  constructor
  · intro h i hi hS
    rw [← happ]
    exact h (eI i) (frozenEquiv eI eK hr ⟨i, hi⟩).property hS
  · intro h i' hi' hS'
    obtain ⟨i, rfl⟩ := eI.surjective i'
    rw [happ]
    exact h i ((apply_mem_range_row_iff eI eK hr i).not.mp hi') hS'

variable {𝕂 R B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Semiring B] [Algebra R B]
  [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  {c : CoefficientSystem 𝕂 R} {u : Rˣ}

private noncomputable def reindexAux (s : Seed c row u B) : Seed c row' u B where
  state := ExchangeData.reindex eI eK hr s.state
  isNormalized := (ExchangeData.isNormalized_reindex_iff eI eK hr c s.state).mpr s.isNormalized
  form := s.form.comp (Finsupp.domLCongr eI.symm).toLinearMap
    (Finsupp.domLCongr eI.symm).toLinearMap
  isAlt := fun a ↦ s.isAlt (Finsupp.domLCongr eI.symm a)
  weights := s.weights ∘ eK.symm
  compatibility := by
    let f := (Finsupp.domLCongr (R := ℤ) (M := ℤ) eI.symm).toLinearMap
    have hform : (s.form.comp f f).toMatrix Finsupp.basisSingleOne =
        s.formMatrix.reindex eI eI := by
      ext i j
      simp only [BilinForm.toMatrix_apply, Finsupp.coe_basisSingleOne, BilinForm.comp_apply,
        f, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_single, Matrix.reindex_apply,
        Matrix.submatrix_apply, formMatrix_apply]
    rw [hform, ExchangeData.reindex_exchange, ExchangeMatrix.reindex_matrix]
    simpa only [formMatrix_def, Matrix.reindex_apply] using s.compatibility.reindex eI eK hr
  chart := s.chart.reindex (Finsupp.domLCongr eI) fun a b ↦ by
    simp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, ← Finsupp.domLCongr_symm,
      LinearEquiv.symm_apply_apply]

private theorem reindexAux_reindexAux {I'' K'' : Type*} [Fintype I''] [DecidableEq I'']
    {row'' : K'' ↪ I''} (fI : I' ≃ I'') (fK : K' ≃ K'')
    (hf : ∀ k, fI (row' k) = row'' (fK k)) (s : Seed c row u B) :
    reindexAux fI fK hf (reindexAux eI eK hr s) =
      reindexAux (eI.trans fI) (eK.trans fK) (fun k ↦ by simp [hr, hf]) s := by
  refine Seed.ext (ExchangeData.reindex_reindex eI eK hr fI fK hf s.state) ?_ ?_
  · apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    simp only [reindexAux, BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.symm_trans,
      ← Finsupp.domLCongr_trans, LinearEquiv.trans_apply]
  · intro a
    simp only [reindexAux, BasedChart.reindex_monomial, Finsupp.domLCongr_symm]
    rw [Equiv.symm_trans, ← Finsupp.domLCongr_trans, LinearEquiv.trans_apply]

private theorem reindexAux_refl (s : Seed c row u B) :
    reindexAux (Equiv.refl I) (Equiv.refl K) (fun _ ↦ rfl) s = s := by
  refine Seed.ext ?_ ?_ ?_
  · exact DFunLike.congr_fun (ExchangeData.reindex_refl (fun k ↦ rfl)) s.state
  · ext a b
    simp [reindexAux]
  · intro a
    simp [reindexAux]

/-- Relabel the coordinate and mutation indices of a seed, preserving its ambient algebra. -/
noncomputable def reindex : Seed c row u B ≃ Seed c row' u B where
  toFun := reindexAux eI eK hr
  invFun := reindexAux eI.symm eK.symm (symm_apply_row eI eK hr)
  left_inv s := by
    rw [reindexAux_reindexAux]
    simp only [Equiv.self_trans_symm, reindexAux_refl]
  right_inv s := by
    rw [reindexAux_reindexAux]
    simp only [Equiv.symm_trans_self, reindexAux_refl]

@[simp]
theorem reindex_state (s : Seed c row u B) :
    (reindex eI eK hr s).state = ExchangeData.reindex eI eK hr s.state := (rfl)

@[simp]
theorem reindex_form_apply (s : Seed c row u B) (a b : I' →₀ ℤ) :
    (reindex eI eK hr s).form a b =
      s.form (Finsupp.domLCongr (R := ℤ) eI.symm a) (Finsupp.domLCongr (R := ℤ) eI.symm b) := (rfl)

@[simp]
theorem reindex_formMatrix (s : Seed c row u B) :
    (reindex eI eK hr s).formMatrix = s.formMatrix.reindex eI eI := by
  ext i j
  simp only [formMatrix_apply, reindex_form_apply, Finsupp.domLCongr_single, Matrix.reindex_apply,
    Matrix.submatrix_apply]

@[simp]
theorem reindex_weights (s : Seed c row u B) :
    (reindex eI eK hr s).weights = s.weights ∘ eK.symm := (rfl)

@[simp]
theorem reindex_monomial (s : Seed c row u B) (a : I' →₀ ℤ) :
    (reindex eI eK hr s).chart.monomial a =
      s.chart.monomial (Finsupp.domLCongr (R := ℤ) eI.symm a) := by
  simp only [reindex, Equiv.coe_fn_mk, reindexAux, BasedChart.reindex_monomial,
    Finsupp.domLCongr_symm]

/-- The inverse relabelling uses the inverse equivalences on rows and directions. -/
@[simp]
theorem reindex_symm :
    (reindex (c := c) (u := u) (B := B) eI eK hr).symm =
      reindex eI.symm eK.symm (fun k ↦ by simp [Equiv.symm_apply_eq, hr]) := (rfl)

@[simp]
theorem reindex_refl :
    reindex (c := c) (u := u) (B := B) (Equiv.refl I) (Equiv.refl K) (fun _ ↦ rfl) =
      Equiv.refl (Seed c row u B) :=
  Equiv.ext reindexAux_refl

/-- Two successive relabellings are the relabelling by the composed equivalences. -/
theorem reindex_trans {I'' K'' : Type*} [Fintype I''] [DecidableEq I'']
    {row'' : K'' ↪ I''} (fI : I' ≃ I'') (fK : K' ≃ K'')
    (hf : ∀ k, fI (row' k) = row'' (fK k)) :
    (reindex (c := c) (u := u) (B := B) eI eK hr).trans (reindex fI fK hf) =
      reindex (eI.trans fI) (eK.trans fK) (fun k ↦ by simp [hr, hf]) :=
  Equiv.ext (reindexAux_reindexAux eI eK hr fI fK hf)

/-- Applying successive relabellings is the same as applying their composite. -/
@[simp]
theorem reindex_reindex {I'' K'' : Type*} [Fintype I''] [DecidableEq I'']
    {row'' : K'' ↪ I''} (fI : I' ≃ I'') (fK : K' ≃ K'')
    (hf : ∀ k, fI (row' k) = row'' (fK k)) (s : Seed c row u B) :
    reindex fI fK hf (reindex eI eK hr s) =
      reindex (eI.trans fI) (eK.trans fK) (fun k ↦ by simp [hr, hf]) s :=
  DFunLike.congr_fun (reindex_trans eI eK hr fI fK hf) s

/-- An exchange at a relabelled direction has the same value in the ambient algebra. -/
@[simp]
theorem exchangeElement_reindex (s : Seed c row u B) (k' : K') :
    (reindex eI eK hr s).exchangeElement k' = s.exchangeElement (eK.symm k') := by
  rw [exchangeElement_def, exchangeElement_def, reindex_state, ExchangeData.reindex_polynomial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [reindex_monomial, ExchangeData.exchangeExponent_reindex]
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]

/-- A relabelled seed has the same admissibility condition. -/
@[simp]
theorem admissible_reindex_iff (s : Seed c row u B) :
    (reindex eI eK hr s).Admissible ↔ s.Admissible := by
  simp only [admissible_iff, reindex_state, ExchangeData.reindex_exchange,
    ExchangeMatrix.reindex_matrix, ExchangeData.valueAtOne_reindex, Matrix.submatrix_apply,
    eK.forall_congr_left, eI.forall_congr_left]

/-- Relabelling commutes with injective transport of the ambient algebra. -/
theorem reindex_map {D : Type*} [Semiring D] [Algebra R D] (s : Seed c row u B)
    (f : B →ₐ[R] D) (hf : Function.Injective f) :
    reindex eI eK hr (s.map f hf) = (reindex eI eK hr s).map f hf := by
  refine Seed.ext (by simp) ?_ (fun a ↦ by simp)
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp

section Mutation

variable [DecidableEq K] [DecidableEq K'] {s t : Seed c row u B} {k : K}

/-- An admitted mutation remains a mutation in the corresponding direction after relabelling. -/
theorem IsMutation.reindex (h : s.IsMutation k t) :
    (reindex eI eK hr s).IsMutation (eK k) (reindex eI eK hr t) where
  state_eq := by
    rw [reindex_state, reindex_state, h.state_eq, ExchangeData.mutation_reindex]
  formMatrix_eq := by
    rw [reindex_formMatrix, reindex_formMatrix, reindex_state, ExchangeData.reindex_exchange,
      ExchangeMatrix.reindex_matrix, h.formMatrix_eq]
    simpa only [Matrix.reindex_apply, Equiv.symm_apply_apply] using
      (formMutation_submatrix row s.state.exchange.matrix s.formMatrix eI.symm.bijective
        (symm_apply_row eI eK hr) (eK k)).symm
  coordinate_eq := by
    simpa only [reindex_monomial, Finsupp.domLCongr_single, exchangeElement_reindex,
      symm_apply_row eI eK hr, Equiv.symm_apply_apply] using h.coordinate_eq
  coordinate_eq_of_ne i hi := by
    simp only [reindex_monomial, Finsupp.domLCongr_single]
    exact h.coordinate_eq_of_ne _ (fun he ↦ hi (by simp [← hr, ← he]))

/-- Relabelling both seeds preserves and reflects the admitted mutation relation. -/
@[simp]
theorem isMutation_reindex_iff :
    (reindex eI eK hr s).IsMutation (eK k) (reindex eI eK hr t) ↔ s.IsMutation k t := by
  refine ⟨fun h ↦ ?_, IsMutation.reindex eI eK hr⟩
  have h' := h.reindex eI.symm eK.symm (symm_apply_row eI eK hr)
  rw [← reindex_symm eI eK hr] at h'
  simpa only [Equiv.symm_apply_apply] using h'

/-- The constructed mutation commutes with relabelling in every admitted direction. -/
theorem reindex_mutation (s : Seed c row u B) (k : K) (h : IsUnit (s.exchangeElement k)) :
    reindex eI eK hr (s.mutation k h) =
      (reindex eI eK hr s).mutation (eK k) (by simpa using h) :=
  (IsMutation.reindex eI eK hr (s.isMutation_mutation k h)).eq_mutation

/-- Simultaneous relabelling preserves reachability. -/
theorem Reachable.reindex (h : s.Reachable t) :
    (Seed.reindex eI eK hr s).Reachable (Seed.reindex eI eK hr t) :=
  h.lift (Seed.reindex eI eK hr) fun _ _ hst ↦
    let ⟨_, hk⟩ := step_iff.mp hst
    (hk.reindex eI eK hr).step

/-- Simultaneous relabelling preserves and reflects reachability between relabelled seeds. -/
@[simp]
theorem reachable_reindex_iff :
    (reindex eI eK hr s).Reachable (reindex eI eK hr t) ↔ s.Reachable t := by
  refine ⟨fun h ↦ ?_, Reachable.reindex eI eK hr⟩
  have h' := Reachable.reindex eI.symm eK.symm (symm_apply_row eI eK hr) h
  rw [← reindex_symm eI eK hr] at h'
  simpa only [Equiv.symm_apply_apply] using h'

end Mutation

/-! ### The frozen inverse set -/

/-- Relabelling pulls back the frozen inverse set of a chart algebra along `frozenEquiv`. -/
@[simp]
theorem chartAlgebra_reindex (s : Seed c row u B)
    (S' : Set {i : I' // i ∉ Set.range row'}) :
    (reindex eI eK hr s).chartAlgebra S' = s.chartAlgebra (frozenEquiv eI eK hr ⁻¹' S') := by
  refine eq_of_forall_ge_iff fun A ↦ ?_
  simp only [chartAlgebra_le_iff, eI.forall_congr_left, eK.forall_congr_left,
    (frozenEquiv eI eK hr).forall_congr_left, Set.mem_preimage, reindex_monomial,
    Finsupp.domLCongr_single, symm_apply_row eI eK hr, Equiv.apply_symm_apply]
  simp only [frozenEquiv_symm, frozenEquiv_apply_val]

/-- Relabelling preserves the chart algebra when the frozen inverse set is transported
by the same relabelling. -/
theorem chartAlgebra_reindex_image (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) :
    (reindex eI eK hr s).chartAlgebra (frozenEquiv eI eK hr '' S) = s.chartAlgebra S := by
  rw [chartAlgebra_reindex, Equiv.preimage_image]

end TauCeti.Seed
