/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Analysis.Calculus.VectorField

/-!
# Pullback of fields in moving charts

On a common open window in the sources of moving local diffeomorphisms `e`,
joint convergence of the chart and inverse derivatives through order `m+1`
and of the original fields through order `m` gives joint convergence through
order `m` of the pulled-back fields. For an endomorphism `J` and a vector
field `X` the fields at `x` are `D(e⁻¹)_{e x} ∘ J(e x) ∘ De_x` and
`D(e⁻¹)_{e x} X(e x)`.

-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private def pullbackIngredients (e : OpenPartialHomeomorph E F)
    (f : F → (F →L[𝕜] F) × F × F) (x : E) :
    (F →L[𝕜] E) × ((F →L[𝕜] F) × F × F) × (E →L[𝕜] F) :=
  (fderiv 𝕜 e.symm (e x), f (e x), fderiv 𝕜 e x)

private theorem contDiffOn_pullbackIngredients {e : OpenPartialHomeomorph E F}
    {f : F → (F →L[𝕜] F) × F × F} {m : ℕ} {S : Set E} {T : Set F}
    (hS : IsOpen S) (hT : IsOpen T)
    (he : ContDiffOn 𝕜 (m + 1 : ℕ) e S) (hr : ContDiffOn 𝕜 (m + 1 : ℕ) e.symm T)
    (hM : MapsTo e S T) (hf : ContDiffOn 𝕜 m f T) :
    ContDiffOn 𝕜 m (pullbackIngredients e f) S := by
  have hle : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hD : ContDiffOn 𝕜 m (fderiv 𝕜 e) S := he.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hR : ContDiffOn 𝕜 m (fderiv 𝕜 e.symm) T := hr.fderiv_of_isOpen hT (by exact_mod_cast le_rfl)
  exact (hR.comp (he.of_le hle) hM).prodMk ((hf.comp (he.of_le hle) hM).prodMk hD)

private theorem tendsto_pullbackIngredients {l : Filter ι} {m : ℕ}
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {f : ι → F → (F →L[𝕜] F) × F × F} {f₀ : F → (F →L[𝕜] F) × F × F}
    {S : Set E} {T : Set F} (hS : IsOpen S) (hT : IsOpen T) {x : E} (hx : x ∈ S)
    (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S) (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T)
    (hM₀ : MapsTo e₀ S T) (hf₀ : ContDiffOn 𝕜 m f₀ T)
    (hE : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S ∧
      ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T ∧ MapsTo (e i) S T ∧ ContDiffOn 𝕜 m (f i) T)
    (hF : TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l (e₀ x))
    (hf : TendstoContDiffAt 𝕜 m f f₀ l (e₀ x)) :
    TendstoContDiffAt 𝕜 m (fun i ↦ pullbackIngredients (e i) (f i))
      (pullbackIngredients e₀ f₀) l x := by
  have hle : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hle' : (m : ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hd : ∀ᶠ i in l, ContDiffOn 𝕜 m (fderiv 𝕜 (e i)) S :=
    hE.mono fun _ hi ↦ hi.1.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hd₀ : ContDiffOn 𝕜 m (fderiv 𝕜 e₀) S := he₀.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hr : ∀ᶠ i in l, ContDiffOn 𝕜 m (fderiv 𝕜 (e i).symm) T :=
    hE.mono fun _ hi ↦ hi.2.1.fderiv_of_isOpen hT (by exact_mod_cast le_rfl)
  have hr₀' : ContDiffOn 𝕜 m (fderiv 𝕜 e₀.symm) T := hr₀.fderiv_of_isOpen hT
    (by exact_mod_cast le_rfl)
  have hFrame := TendstoContDiffAt.comp_of_contDiffOn hS hT hx (he₀.of_le hle) hr₀' hM₀
    ((hE.and hr).mono fun _ hi ↦ ⟨hi.1.1.of_le hle, hi.2, hi.1.2.2.1⟩)
    (hF.of_le hle') hR.fderiv_right
  have hField := TendstoContDiffAt.comp_of_contDiffOn hS hT hx (he₀.of_le hle) hf₀ hM₀
    (hE.mono fun _ hi ↦ ⟨hi.1.of_le hle, hi.2.2.2, hi.2.2.1⟩) (hF.of_le hle') hf
  have hOnFrame := (hE.and hr).mono fun _ hi ↦ hi.2.comp (hi.1.1.of_le hle) hi.1.2.2.1
  have hOnField := hE.mono fun _ hi ↦ hi.2.2.2.comp (hi.1.of_le hle) hi.2.2.1
  have hCField := hf₀.comp (he₀.of_le hle) hM₀
  exact TendstoContDiffAt.prodMk_of_contDiffOn hS hx (hr₀'.comp (he₀.of_le hle) hM₀)
    (hCField.prodMk hd₀) hOnFrame ((hOnField.and hd).mono fun _ hi ↦ hi.1.prodMk hi.2)
    hFrame (TendstoContDiffAt.prodMk_of_contDiffOn hS hx hCField hd₀ hOnField hd hField
      hF.fderiv_right)

/-- The endomorphism and two vector fields pulled back along a family of local
diffeomorphisms converge jointly in derivatives through order `m` on a fixed open window.
The forward and inverse chart jets through order `m+1` and the field jets through order
`m` suffice. The target need only contain the eventual images of the source window. -/
theorem tendstoContDiffAt_pullbackEnd_and_vectorFields {l : Filter ι} {m : ℕ}
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {f : ι → F → (F →L[𝕜] F) × F × F} {f₀ : F → (F →L[𝕜] F) × F × F}
    {S : Set E} {T : Set F} (hS : IsOpen S) (hT : IsOpen T)
    (hSub₀ : S ⊆ e₀.source) (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S)
    (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T) (hM₀ : MapsTo e₀ S T)
    (hf₀ : ContDiffOn 𝕜 m f₀ T)
    (hE : ∀ᶠ i in l, S ⊆ (e i).source ∧ ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S ∧
      ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T ∧ MapsTo (e i) S T ∧ ContDiffOn 𝕜 m (f i) T)
    (hF : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : ∀ y ∈ T, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l y)
    (hf : ∀ y ∈ T, TendstoContDiffAt 𝕜 m f f₀ l y) :
    ContDiffOn 𝕜 m (fun x ↦
      (e₀.pullbackEnd (Prod.fst ∘ f₀) x, VectorField.pullback 𝕜 e₀ (fun y ↦ (f₀ y).2.1) x,
        VectorField.pullback 𝕜 e₀ (fun y ↦ (f₀ y).2.2) x)) S ∧
      (∀ᶠ i in l, ContDiffOn 𝕜 m (fun x ↦
        ((e i).pullbackEnd (Prod.fst ∘ f i) x, VectorField.pullback 𝕜 (e i) (fun y ↦ (f i y).2.1) x,
          VectorField.pullback 𝕜 (e i) (fun y ↦ (f i y).2.2) x)) S) ∧
      ∀ x ∈ S, TendstoContDiffAt 𝕜 m (fun i z ↦
        ((e i).pullbackEnd (Prod.fst ∘ f i) z, VectorField.pullback 𝕜 (e i) (fun y ↦ (f i y).2.1) z,
          VectorField.pullback 𝕜 (e i) (fun y ↦ (f i y).2.2) z))
        (fun z ↦ (e₀.pullbackEnd (Prod.fst ∘ f₀) z,
          VectorField.pullback 𝕜 e₀ (fun y ↦ (f₀ y).2.1) z,
          VectorField.pullback 𝕜 e₀ (fun y ↦ (f₀ y).2.2) z)) l x := by
  let pulled := fun (c : OpenPartialHomeomorph E F) (g : F → (F →L[𝕜] F) × F × F) (x : E) ↦
    (c.pullbackEnd (Prod.fst ∘ g) x, VectorField.pullback 𝕜 c (fun y ↦ (g y).2.1) x,
      VectorField.pullback 𝕜 c (fun y ↦ (g y).2.2) x)
  change ContDiffOn 𝕜 m (pulled e₀ f₀) S ∧
    (∀ᶠ i in l, ContDiffOn 𝕜 m (pulled (e i) (f i)) S) ∧
    ∀ x ∈ S, TendstoContDiffAt 𝕜 m (fun i ↦ pulled (e i) (f i)) (pulled e₀ f₀) l x
  let assemble : (F →L[𝕜] E) × ((F →L[𝕜] F) × F × F) × (E →L[𝕜] F) →
      (E →L[𝕜] E) × E × E :=
    fun x ↦ (x.1.comp (x.2.1.1.comp x.2.2), x.1 x.2.1.2.1, x.1 x.2.1.2.2)
  have hAs : ContDiff 𝕜 m assemble := by
    unfold assemble
    fun_prop
  have hEq (c : OpenPartialHomeomorph E F) (g : F → (F →L[𝕜] F) × F × F)
      (hc : S ⊆ c.source) (he : ContDiffOn 𝕜 (m + 1 : ℕ) c S)
      (hr : ContDiffOn 𝕜 (m + 1 : ℕ) c.symm T) (hM : MapsTo c S T) :
      EqOn (assemble ∘ pullbackIngredients c g) (pulled c g) S := by
    intro x hx
    have hn : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hd := (he.differentiableOn hn).differentiableAt (hS.mem_nhds hx)
    have hd' := (hr.differentiableOn hn).differentiableAt (hT.mem_nhds (hM hx))
    simp only [Function.comp_apply, pulled, assemble, pullbackIngredients, pullbackEnd_def,
      c.vectorFieldPullback_apply _ (hc hx) hd hd']
  have hI₀ := contDiffOn_pullbackIngredients hS hT he₀ hr₀ hM₀ hf₀
  have hI := hE.mono fun _ hi ↦
    contDiffOn_pullbackIngredients hS hT hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
  have hEq₀ := hEq e₀ f₀ hSub₀ he₀ hr₀ hM₀
  have hEqE := hE.mono fun i hi ↦ hEq (e i) (f i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
  refine ⟨(hAs.comp_contDiffOn hI₀).congr hEq₀.symm,
    (hI.and hEqE).mono fun _ hi ↦ (hAs.comp_contDiffOn hi.1).congr hi.2.symm, ?_⟩
  intro x hx
  have hConv := tendsto_pullbackIngredients hS hT hx he₀ hr₀ hM₀ hf₀
    (hE.mono fun _ hi ↦ hi.2) (hF x hx) (hR _ (hM₀ hx)) (hf _ (hM₀ hx))
  have hCompose := TendstoContDiffAt.comp_of_contDiffOn hS isOpen_univ hx hI₀ hAs.contDiffOn
    (mapsTo_univ _ _) (hI.mono fun _ hi ↦ ⟨hi, hAs.contDiffOn, mapsTo_univ _ _⟩) hConv
    (hAs.contDiffAt.tendstoContDiffAt_const)
  exact hCompose.congr_of_eqOn (hS.mem_nhds hx) hEqE hEq₀

end OpenPartialHomeomorph
