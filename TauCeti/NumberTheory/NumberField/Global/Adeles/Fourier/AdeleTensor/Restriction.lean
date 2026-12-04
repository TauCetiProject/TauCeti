/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial

/-!
# Restriction to and integration along subspaces of an adelic vector space

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), let
`V` be a finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`, and give `U_𝔸` the self-dual
measure `adeleTensorSelfDualHaar K U` for every finite-dimensional `K`-vector space `U`.

For a subspace `U` of `V` and `g ∈ S(V_𝔸)`, the integral `y ↦ ∫_(U_𝔸) g (y + z) dz` along `U_𝔸`
depends only on the image of `y` in `(V ⧸ U)_𝔸` and is a Schwartz–Bruhat function there
(`exists_mem_adeleTensorSchwartzBruhat_integral_add`).

Let `B` be a nondegenerate bilinear form on `V`, `W` a subspace and
`W^⊥ = {y | ∀ w ∈ W, B w y = 0}` (`W.orthogonalBilin B`). Then `W_𝔸` is paired with `V_𝔸` by
`ψ (B_𝔸 (w, y))`, and this pairing identifies the dual of `W_𝔸` with `V_𝔸 / W^⊥_𝔸 = (V ⧸ W^⊥)_𝔸`.
For `f ∈ S(V_𝔸)`, whose restriction `f|_(W_𝔸)` lies in `S(W_𝔸)`
(`comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat`), the transform of `f|_(W_𝔸)` for this
pairing is

`y ↦ ∫_(W^⊥_𝔸) f̂ (y + z) dz` (`fourierIntegral_comp_baseChange_subtype`),

where `f̂` is the transform on `V_𝔸` for `ψ (B_𝔸 (·, ·))`. In particular it is a Schwartz–Bruhat
function on `(V ⧸ W^⊥)_𝔸`
(`exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype`).

Both statements reduce to the coordinate case `V = K^(ι ⊕ κ)`, `W = K^ι` with the dot product
(`integral_comp_sumElim_mem_adelePiSchwartzBruhat`, `adelePiFourier_comp_sumElim_zero`): a basis
`c` of `V` extending a basis of `W`, and the basis `b` with `B (c i) (b j) = δᵢⱼ`, whose
`κ`-vectors span `W^⊥`, put `f` and `f̂` in these coordinates
(`fourierIntegral_baseChange_eq_adelePiFourier`).

## Main results

* `exists_mem_adeleTensorSchwartzBruhat_integral_add`: integration along `U_𝔸` maps `S(V_𝔸)` to
  `S((V ⧸ U)_𝔸)`.
* `fourierIntegral_comp_baseChange_subtype`: the transform of `f|_(W_𝔸)` is
  `y ↦ ∫_(W^⊥_𝔸) f̂ (y + z) dz`.
* `exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype`:
  the transform of `f|_(W_𝔸)` is a Schwartz–Bruhat function on `(V ⧸ W^⊥)_𝔸`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-! ### Coordinates adapted to a subspace -/

section Coordinates

variable {ι κ η : Type*} {U : Submodule K V}

omit [FiniteDimensional K V] in
/-- The coordinates in `e` of the image in `V_𝔸` of `u ∈ U_𝔸`, for a basis `eU` of `U` whose
vectors are those of `e` along `σ`. -/
private theorem equivFun_baseChange_subtype_apply [Finite η] [Fintype κ] [DecidableEq η]
    (e : Basis η K V)
    (eU : Basis κ K U) {σ : κ → η} (he : ∀ k, (eU k : V) = e (σ k)) (u : 𝔸[K] ⊗[K] U) (j : η) :
    (e.baseChange 𝔸[K]).equivFun (U.subtype.baseChange 𝔸[K] u) j =
      ∑ k, if σ k = j then (eU.baseChange 𝔸[K]).equivFun u k else 0 := by
  conv_lhs => rw [← (eU.baseChange 𝔸[K]).sum_equivFun u]
  have h (k : κ) :
      U.subtype.baseChange 𝔸[K] (eU.baseChange 𝔸[K] k) = e.baseChange 𝔸[K] (σ k) := by
    rw [Basis.baseChange_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, he]
  simp only [_root_.map_sum, map_smul, h, Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

omit [FiniteDimensional K V] in
/-- If the vectors of a basis `eU` of `U` are the `κ`-vectors of a basis `e` of `V`, the image of
`u ∈ U_𝔸` in `V_𝔸` has coordinates `(0, u)` in `e`. -/
private theorem equivFun_baseChange_subtype_inr [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) K V)
    (eU : Basis κ K U) (he : ∀ k, (eU k : V) = e (.inr k))
    (u : 𝔸[K] ⊗[K] U) :
    (e.baseChange 𝔸[K]).equivFun (U.subtype.baseChange 𝔸[K] u) =
      Sum.elim (0 : ι → 𝔸[K]) ((eU.baseChange 𝔸[K]).equivFun u) := by
  classical
  cases nonempty_fintype κ
  funext j
  rcases j with i | k <;> simp [equivFun_baseChange_subtype_apply e eU he]

omit [FiniteDimensional K V] in
/-- If the vectors of a basis `eU` of `U` are the `ι`-vectors of a basis `e` of `V`, the image of
`u ∈ U_𝔸` in `V_𝔸` has coordinates `(u, 0)` in `e`. -/
private theorem equivFun_baseChange_subtype_inl [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) K V)
    (eU : Basis ι K U) (he : ∀ i, (eU i : V) = e (.inl i))
    (u : 𝔸[K] ⊗[K] U) :
    (e.baseChange 𝔸[K]).equivFun (U.subtype.baseChange 𝔸[K] u) =
      Sum.elim ((eU.baseChange 𝔸[K]).equivFun u) (0 : κ → 𝔸[K]) := by
  classical
  cases nonempty_fintype ι
  funext j
  rcases j with i | k <;> simp [equivFun_baseChange_subtype_apply e eU he]

omit [FiniteDimensional K V] in
/-- If the `κ`-vectors of a basis `e` of `V` lie in `U` and the images of its `ι`-vectors form a
basis `q` of `V ⧸ U`, the image of `y ∈ V_𝔸` in `(V ⧸ U)_𝔸` has the `ι`-coordinates of `y` in
`e` as its coordinates in `q`. -/
private theorem equivFun_baseChange_mkQ [Finite ι] [Finite κ] (e : Basis (ι ⊕ κ) K V)
    (q : Basis ι K (V ⧸ U)) (hq : ∀ i, q i = U.mkQ (e (.inl i))) (hU : ∀ k, e (.inr k) ∈ U)
    (y : 𝔸[K] ⊗[K] V) :
    (q.baseChange 𝔸[K]).equivFun (U.mkQ.baseChange 𝔸[K] y) =
      fun i ↦ (e.baseChange 𝔸[K]).equivFun y (.inl i) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  conv_lhs => rw [← (e.baseChange 𝔸[K]).sum_equivFun y]
  have h (j : ι ⊕ κ) :
      U.mkQ.baseChange 𝔸[K] (e.baseChange 𝔸[K] j) = Sum.elim (q.baseChange 𝔸[K]) 0 j := by
    rcases j with i | k
    · rw [Basis.baseChange_apply, LinearMap.baseChange_tmul, ← hq, Sum.elim_inl,
        Basis.baseChange_apply]
    · rw [Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).2 (hU k), TensorProduct.tmul_zero, Sum.elim_inr,
        Pi.zero_apply]
  funext i
  simp only [_root_.map_sum, map_smul, h]
  rw [Fintype.sum_sum_type]
  simp [Finsupp.single_apply]

variable [TopologicalSpace (𝔸[K] ⊗[K] U)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] U)]
  [MeasurableSpace (𝔸[K] ⊗[K] U)] [BorelSpace (𝔸[K] ⊗[K] U)] [FiniteDimensional K U]

omit [FiniteDimensional K V] in
/-- **Integration along `U_𝔸` in coordinates**: if the vectors of a basis `eU` of `U` are the
`κ`-vectors of a basis `e` of `V`, then for `y ∈ V_𝔸` with coordinates `(a, t)` in `e`,
`∫_(U_𝔸) g (y + z) dz = ∫ g (a, z) dz`, the integral along the second factor of `𝔸^ι × 𝔸^κ`. -/
private theorem integral_add_baseChange_subtype [Finite ι] [Fintype κ] (e : Basis (ι ⊕ κ) K V)
    (eU : Basis κ K U) (he : ∀ k, (eU k : V) = e (.inr k))
    (g : 𝔸[K] ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    ∫ z, g (y + U.subtype.baseChange 𝔸[K] z) ∂adeleTensorSelfDualHaar K U =
      ∫ z, g ((e.baseChange 𝔸[K]).equivFun.symm
          (Sum.elim (fun i ↦ (e.baseChange 𝔸[K]).equivFun y (.inl i)) z))
        ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
  classical
  set Y := (e.baseChange 𝔸[K]).equivFun y
  rw [← integral_add_left_eq_self (μ := Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)
    (fun z ↦ g ((e.baseChange 𝔸[K]).equivFun.symm (Sum.elim (fun i ↦ Y (.inl i)) z)))
    (fun k ↦ Y (.inr k)), ← (measurePreserving_equivFunHomeomorph_baseChange eU).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun u ↦ congrArg g ?_)
  apply (e.baseChange 𝔸[K]).equivFun.injective
  rw [LinearEquiv.apply_symm_apply, map_add, equivFun_baseChange_subtype_inr e eU he]
  funext j
  rcases j with i | k <;> simp [Y]

end Coordinates

/-! ### Integration along a subspace -/

section Integration

/-- **Integration along a subspace preserves the Schwartz–Bruhat class**: for a subspace `U` of `V`
and `g ∈ S(V_𝔸)`, the function `y ↦ ∫_(U_𝔸) g (y + z) dz` on `V_𝔸` is `h ∘ π` for the projection
`π : V_𝔸 → (V ⧸ U)_𝔸` and some `h ∈ S((V ⧸ U)_𝔸)`. -/
theorem exists_mem_adeleTensorSchwartzBruhat_integral_add (U : Submodule K V)
    [TopologicalSpace (𝔸[K] ⊗[K] U)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] U)]
    [MeasurableSpace (𝔸[K] ⊗[K] U)] [BorelSpace (𝔸[K] ⊗[K] U)]
    {g : 𝔸[K] ⊗[K] V → ℂ} (hg : g ∈ adeleTensorSchwartzBruhat K V) :
    ∃ h ∈ adeleTensorSchwartzBruhat K (V ⧸ U), ∀ y,
      ∫ z, g (y + U.subtype.baseChange 𝔸[K] z) ∂adeleTensorSelfDualHaar K U =
        h (U.mkQ.baseChange 𝔸[K] y) := by
  classical
  obtain ⟨C, hC⟩ := U.exists_isCompl
  set bC := Module.finBasis K C
  set bU := Module.finBasis K U
  set e := (bC.prod bU).map (Submodule.prodEquivOfIsCompl C U hC.symm)
  have he (k) : (bU k : V) = e (.inr k) := by
    simp [e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  set q := bC.map (Submodule.quotientEquivOfIsCompl U C hC).symm
  have hq (i) : q i = U.mkQ (e (.inl i)) := by
    simp [q, e, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  have hG := (mem_adeleTensorSchwartzBruhat_iff e).1 hg
  refine ⟨(fun a ↦ ∫ z, (g ∘ (e.baseChange 𝔸[K]).equivFun.symm) (Sum.elim a z)
      ∂Measure.pi fun _ ↦ adeleSelfDualHaar K) ∘ (q.baseChange 𝔸[K]).equivFun, ?_, fun y ↦ ?_⟩
  · rw [mem_adeleTensorSchwartzBruhat_iff q]
    convert integral_comp_sumElim_mem_adelePiSchwartzBruhat hG using 1
    funext a
    simp
  · rw [integral_add_baseChange_subtype e bU he, comp_apply,
      equivFun_baseChange_mkQ e q hq fun k ↦ he k ▸ (bU k).property]
    rfl

end Integration

/-! ### The transform of a restriction -/

section Restriction

variable {ι κ : Type*} {B : LinearMap.BilinForm K V}

omit [NumberField K] [FiniteDimensional K V] in
/-- For a basis `c` of `V` whose `ι`-vectors form a basis of `W`, the `κ`-vectors of the basis `b`
with `B (c i) (b j) = δᵢⱼ` span `W^⊥ = {y | ∀ w ∈ W, B w y = 0}`. -/
private theorem span_range_dualBasis_flip_inr [Finite ι] [Finite κ] [DecidableEq ι]
    [DecidableEq κ] (hB : B.Nondegenerate)
    (c : Basis (ι ⊕ κ) K V) {W : Submodule K V} (bW : Basis ι K W)
    (hc : ∀ i, (bW i : V) = c (.inl i)) :
    Submodule.span K (Set.range (B.flip.dualBasis hB.flip c ∘ Sum.inr)) = W.orthogonalBilin B := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  set b := B.flip.dualBasis hB.flip c
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy ↦ ?_
  · rintro _ ⟨k, rfl⟩
    have h : (B.flip (b (.inr k))).comp W.subtype = 0 :=
      bW.ext fun i ↦ by simp [b, hc, LinearMap.BilinForm.apply_dualBasis_left]
    exact fun n hn ↦ LinearMap.congr_fun h ⟨n, hn⟩
  · rw [← b.sum_repr y, Fintype.sum_sum_type]
    have h0 (i : ι) : b.repr y (.inl i) = 0 := by
      simpa [b, ← hc] using hy _ (bW i).property
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **The transform of a restriction**: let `B` be a nondegenerate form on `V`, `W` a subspace
and `W^⊥ = {y | ∀ w ∈ W, B w y = 0}` (`W.orthogonalBilin B`). For `f ∈ S(V_𝔸)` and `y ∈ V_𝔸`, the
transform of the restriction `f|_(W_𝔸)` for the pairing `ψ (B_𝔸 (w, y))` of `W_𝔸` with `V_𝔸` and the
self-dual measure of `W_𝔸` is `∫_(W^⊥_𝔸) f̂ (y + z) dz`, where `f̂` is the transform on `V_𝔸`
for `ψ (B_𝔸 (·, ·))` and the self-dual measures. -/
theorem fourierIntegral_comp_baseChange_subtype (hB : B.Nondegenerate) (W : Submodule K V)
    [TopologicalSpace (𝔸[K] ⊗[K] W)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W)]
    [MeasurableSpace (𝔸[K] ⊗[K] W)] [BorelSpace (𝔸[K] ⊗[K] W)]
    [TopologicalSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    [MeasurableSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)] [BorelSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K W)
        (B.baseChange 𝔸[K] ∘ₗ W.subtype.baseChange 𝔸[K]) (f ∘ W.subtype.baseChange 𝔸[K]) y =
      ∫ z, VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f (y + (W.orthogonalBilin B).subtype.baseChange 𝔸[K] z)
        ∂adeleTensorSelfDualHaar K (W.orthogonalBilin B) := by
  classical
  obtain ⟨C, hC⟩ := W.exists_isCompl
  set bW := Module.finBasis K W
  set c := (bW.prod (Module.finBasis K C)).map (Submodule.prodEquivOfIsCompl W C hC)
  have hc (i) : (bW i : V) = c (.inl i) := by
    simp [c, Basis.prod_apply, Submodule.coe_prodEquivOfIsCompl']
  set b := B.flip.dualBasis hB.flip c
  have hbc : B.dualBasis hB b = c := LinearMap.BilinForm.dualBasis_dualBasis_flip hB c
  set bP := (Basis.span (b.linearIndependent.comp _ Sum.inr_injective)).map
    (LinearEquiv.ofEq _ _ (span_range_dualBasis_flip_inr hB c bW hc))
  have hbP (k) : (bP k : V) = b (.inr k) := by
    simp [bP, Basis.span_apply]
  have hF := (mem_adeleTensorSchwartzBruhat_iff c).1 hf
  rw [integral_add_baseChange_subtype b bP hbP]
  simp_rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, hbc, LinearEquiv.apply_symm_apply]
  rw [← adelePiFourier_comp_sumElim_zero hF, VectorFourier.fourierIntegral, adelePiFourier_apply,
    ← (measurePreserving_equivFunHomeomorph_baseChange bW).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hw : W.subtype.baseChange 𝔸[K] w = (c.baseChange 𝔸[K]).equivFun.symm
      (Sum.elim ((bW.baseChange 𝔸[K]).equivFun w) (0 : Fin (finrank K C) → 𝔸[K])) := by
    rw [LinearEquiv.eq_symm_apply, equivFun_baseChange_subtype_inl c bW hc]
  simp only [Homeomorph.toMeasurableEquiv_coe, TauCeti.ModuleTopology.equivFunHomeomorph_apply,
    LinearMap.comp_apply, comp_apply, hw, LinearMap.BilinForm.baseChange_eq_sum_dualBasis hB b, hbc,
    LinearEquiv.apply_symm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- **The transform of a restriction is Schwartz–Bruhat on `(V ⧸ W^⊥)_𝔸`**: for a nondegenerate
`B`, a subspace `W` and `f ∈ S(V_𝔸)`, the transform of `f|_(W_𝔸)` for the pairing `ψ (B_𝔸 (w, y))`
of `W_𝔸` with `V_𝔸` is `h ∘ π` for the projection `π : V_𝔸 → (V ⧸ W^⊥)_𝔸` and some
`h ∈ S((V ⧸ W^⊥)_𝔸)`. -/
theorem exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype
    (hB : B.Nondegenerate) (W : Submodule K V)
    [TopologicalSpace (𝔸[K] ⊗[K] W)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W)]
    [MeasurableSpace (𝔸[K] ⊗[K] W)] [BorelSpace (𝔸[K] ⊗[K] W)]
    [TopologicalSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    [MeasurableSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    [BorelSpace (𝔸[K] ⊗[K] W.orthogonalBilin B)]
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    ∃ h ∈ adeleTensorSchwartzBruhat K (V ⧸ W.orthogonalBilin B), ∀ y,
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K W)
          (B.baseChange 𝔸[K] ∘ₗ W.subtype.baseChange 𝔸[K]) (f ∘ W.subtype.baseChange 𝔸[K]) y =
        h ((W.orthogonalBilin B).mkQ.baseChange 𝔸[K] y) := by
  obtain ⟨h, hh, hy⟩ := exists_mem_adeleTensorSchwartzBruhat_integral_add (W.orthogonalBilin B)
    (fourierIntegral_mem_adeleTensorSchwartzBruhat hB hf)
  exact ⟨h, hh, fun y ↦ (fourierIntegral_comp_baseChange_subtype hB W hf y).trans (hy y)⟩

end Restriction

end TauCeti.GlobalNumberFields
