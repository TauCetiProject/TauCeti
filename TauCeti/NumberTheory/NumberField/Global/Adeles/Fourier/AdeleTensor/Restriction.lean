/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial
public import TauCeti.LinearAlgebra.Basis.BaseChange.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Orthogonal

/-!
# Restriction to and integration along subspaces of an adelic vector space

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), let
`V` be a finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`, and give `U_𝔸` the self-dual
measure `adeleTensorSelfDualHaar K U` for every finite-dimensional `K`-vector space `U`.

For a subspace `U` of `V` and `g ∈ S(V_𝔸)`, the integral `y ↦ ∫_(U_𝔸) g (y + z) dz` along `U_𝔸`
depends only on the image of `y` in `(V ⧸ U)_𝔸` and is a Schwartz–Bruhat function there
(`Submodule.exists_mem_adeleTensorSchwartzBruhat_integral_add`).

Let `B` be a bilinear form on `V`, `W` a subspace and `W^⊥ = {y | ∀ w ∈ W, B w y = 0}`
(`W.orthogonalBilin B`). Then `W_𝔸` is paired with `V_𝔸` by `ψ (B_𝔸 (w, y))`, and for
`f ∈ S(V_𝔸)`, whose restriction `f|_(W_𝔸)` lies in `S(W_𝔸)`
(`comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat`), the transform of `f|_(W_𝔸)` for this
pairing is a Schwartz–Bruhat function on `(V ⧸ W^⊥)_𝔸`
(`Submodule.exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype`), since
`y ↦ (w ↦ B w y)` embeds `V ⧸ W^⊥` in the dual of `W`. When `B` is nondegenerate this pairing
identifies the dual of `W_𝔸` with `V_𝔸 / W^⊥_𝔸 = (V ⧸ W^⊥)_𝔸`, and the transform of `f|_(W_𝔸)` is

`y ↦ ∫_(W^⊥_𝔸) f̂ (y + z) dz` (`fourierIntegral_comp_baseChange_subtype`),

where `f̂` is the transform on `V_𝔸` for `ψ (B_𝔸 (·, ·))`.

The integral along `U_𝔸` and the restriction formula reduce to the coordinate case
`V = K^(ι ⊕ κ)`, `W = K^ι` with the dot product (`integral_comp_sumElim_mem_adelePiSchwartzBruhat`,
`adelePiFourier_comp_sumElim_zero`): a basis `c` of `V` extending a basis of `W`, and the basis `b`
with `B (c i) (b j) = δᵢⱼ`, whose `κ`-vectors span `W^⊥`
(`LinearMap.BilinForm.span_range_flip_dualBasis_inr`), put `f` and `f̂` in these coordinates
(`fourierIntegral_baseChange_eq_adelePiFourier`, `Module.Basis.baseChange_equivFun_baseChange_mkQ`,
`Module.Basis.baseChange_equivFun_baseChange_subtype_inl`).

## Main results

* `Submodule.exists_mem_adeleTensorSchwartzBruhat_integral_add`: integration along `U_𝔸` maps
  `S(V_𝔸)` to `S((V ⧸ U)_𝔸)`.
* `fourierIntegral_comp_baseChange_subtype`: for nondegenerate `B`, the transform of `f|_(W_𝔸)` is
  `y ↦ ∫_(W^⊥_𝔸) f̂ (y + z) dz`.
* `Submodule.exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype`:
  for any `B`, the transform of `f|_(W_𝔸)` is a Schwartz–Bruhat function on `(V ⧸ W^⊥)_𝔸`.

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

variable {ι κ : Type*} {U : Submodule K V}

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
  rw [LinearEquiv.apply_symm_apply, map_add, e.baseChange_equivFun_baseChange_subtype_inr eU he]
  funext j
  rcases j with i | k <;> simp [Y]

end Coordinates

/-! ### The transform of a restriction -/

section Restriction

variable {B : LinearMap.BilinForm K V}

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
  have hW : Submodule.span K (Set.range (c ∘ Sum.inl)) = W := by
    rw [show c ∘ Sum.inl = W.subtype ∘ bW from funext fun i ↦ (hc i).symm, Set.range_comp,
      ← Submodule.map_span, bW.span_eq, Submodule.map_top, Submodule.range_subtype]
  set bP := (Basis.span (b.linearIndependent.comp _ Sum.inr_injective)).map
    (LinearEquiv.ofEq _ _ (hW ▸ LinearMap.BilinForm.span_range_flip_dualBasis_inr hB c))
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
    rw [LinearEquiv.eq_symm_apply, c.baseChange_equivFun_baseChange_subtype_inl bW hc]
  simp only [Homeomorph.toMeasurableEquiv_coe, TauCeti.ModuleTopology.equivFunHomeomorph_apply,
    LinearMap.comp_apply, comp_apply, hw, LinearMap.BilinForm.baseChange_eq_sum_dualBasis hB b, hbc,
    LinearEquiv.apply_symm_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero]

end Restriction

end TauCeti.GlobalNumberFields

namespace Submodule

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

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
      e.baseChange_equivFun_baseChange_mkQ q hq fun k ↦ he k ▸ (bU k).property]
    rfl

end Integration

/-! ### The transform of a restriction as a function on `(V ⧸ W^⊥)_𝔸` -/

section Quotient

/-- **The transform of a restriction is Schwartz–Bruhat on `(V ⧸ W^⊥)_𝔸`**: for any bilinear form
`B` on `V`, a subspace `W` and `f ∈ S(V_𝔸)`, the transform of `f|_(W_𝔸)` for the pairing
`ψ (B_𝔸 (w, y))` of `W_𝔸` with `V_𝔸` and the self-dual measure of `W_𝔸` is `h ∘ π` for the
projection `π : V_𝔸 → (V ⧸ W^⊥)_𝔸`, `W^⊥ = {y | ∀ w ∈ W, B w y = 0}`, and some
`h ∈ S((V ⧸ W^⊥)_𝔸)`. No nondegeneracy of `B` is needed: `y ↦ (w ↦ B w y)` induces an injection
of `V ⧸ W^⊥` into the dual of `W`, and `h` is the transform on `W_𝔸` pulled back along it. -/
theorem exists_mem_adeleTensorSchwartzBruhat_fourierIntegral_comp_baseChange_subtype
    (W : Submodule K V) (B : LinearMap.BilinForm K V)
    [TopologicalSpace (𝔸[K] ⊗[K] W)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W)]
    [MeasurableSpace (𝔸[K] ⊗[K] W)] [BorelSpace (𝔸[K] ⊗[K] W)]
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    ∃ h ∈ adeleTensorSchwartzBruhat K (V ⧸ W.orthogonalBilin B), ∀ y,
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K W)
          (B.baseChange 𝔸[K] ∘ₗ W.subtype.baseChange 𝔸[K]) (f ∘ W.subtype.baseChange 𝔸[K]) y =
        h ((W.orthogonalBilin B).mkQ.baseChange 𝔸[K] y) := by
  classical
  set bW := Module.finBasis K W
  set BW : LinearMap.BilinForm K W := bW.toDual
  have hBW : BW.Nondegenerate :=
    ⟨fun w hw ↦ bW.ext_elem fun i ↦ by simpa [BW, Basis.toDual_apply_left] using hw (bW i),
      fun v hv ↦ bW.ext_elem fun i ↦ by simpa [BW, Basis.toDual_apply_right] using hv (bW i)⟩
  set φ : V →ₗ[K] W := ∑ i, (B (bW i : V)).smulRight (bW i)
  have hφ (w : W) (y : V) : B (w : V) y = BW w (φ y) := by
    conv_lhs => rw [← bW.sum_repr w, Submodule.coe_sum, _root_.map_sum, LinearMap.sum_apply]
    simp [φ, BW, Basis.toDual_apply_left, mul_comm]
  have hle : W.orthogonalBilin B ≤ LinearMap.ker φ := fun y hy ↦ by
    simp [φ, hy _ (bW _).property]
  have hinj : Injective ((W.orthogonalBilin B).liftQ φ hle) := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun y hy w hw ↦ ?_
    rw [show w = ((⟨w, hw⟩ : W) : V) from rfl, hφ, LinearMap.mem_ker.1 hy, map_zero]
  have hL (w : 𝔸[K] ⊗[K] W) (y : 𝔸[K] ⊗[K] V) :
      (B.baseChange 𝔸[K] ∘ₗ W.subtype.baseChange 𝔸[K]) w y =
        BW.baseChange 𝔸[K] w (φ.baseChange 𝔸[K] y) := by
    induction w using TensorProduct.inductionOn with
    | tmul a w =>
      induction y using TensorProduct.inductionOn with
      | tmul a' y => simp [hφ]
      | add y y' hy hy' => simp only [map_add, hy, hy']
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
  refine ⟨VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K W)
      (BW.baseChange 𝔸[K]) (f ∘ W.subtype.baseChange 𝔸[K]) ∘
        ((W.orthogonalBilin B).liftQ φ hle).baseChange 𝔸[K],
    comp_baseChange_mem_adeleTensorSchwartzBruhat hinj
      (fourierIntegral_mem_adeleTensorSchwartzBruhat hBW
        (comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat W hf)), fun y ↦ ?_⟩
  rw [comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, Submodule.liftQ_mkQ]
  simp only [VectorFourier.fourierIntegral, hL]

end Quotient

end Submodule
