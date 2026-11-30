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

A moving local diffeomorphism and its inverse may be compared on common open windows.
Joint convergence of their derivatives through order `m+1` implies convergence through
order `m` of the actual pulled-back endomorphism and vector fields. The formula uses the
available derivative of the inverse and the chain rules for joint derivative convergence.
In a graph chart, two vector fields carry the two source directions in the weak
Cauchy–Riemann forcing, and the vertical endomorphism gives its principal field.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

private theorem tendsto_fderiv_family
    {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι}
    {f : ι → E → F} {f₀ : E → F} {x : E} {k : ℕ}
    (h : TendstoContDiffAt 𝕜 ((k + 1 : ℕ) : ℕ∞) f f₀ l x) :
    TendstoContDiffAt 𝕜 k (fun i ↦ fderiv 𝕜 (f i)) (fderiv 𝕜 f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro j hj
  let L := continuousMultilinearCurryRightEquiv' 𝕜 j E F
  have hL (g : E → F) (y : E) :
      L (iteratedFDeriv 𝕜 (j + 1) g y) = iteratedFDeriv 𝕜 j (fderiv 𝕜 g) y := by
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, L,
      LinearIsometryEquiv.apply_symm_apply]
  have hle : ((j + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.succ_le_succ (by exact_mod_cast hj)
  simpa only [Function.comp_def, hL] using
    (L.continuous.tendsto _).comp (h.tendsto_iteratedFDeriv hle)

private theorem tendsto_comp_on
    {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {l : Filter ι} {k : ℕ} {S : Set E} {T : Set F} (hS : IsOpen S) (hT : IsOpen T)
    {f : ι → E → F} {g : ι → F → G} {f₀ : E → F} {g₀ : F → G} {x : E} (hx : x ∈ S)
    (hf₀ : ContDiffOn 𝕜 k f₀ S) (hg₀ : ContDiffOn 𝕜 k g₀ T) (hM : MapsTo f₀ S T)
    (hfg : ∀ᶠ i in l, ContDiffOn 𝕜 k (f i) S ∧ ContDiffOn 𝕜 k (g i) T ∧ MapsTo (f i) S T)
    (hf : TendstoContDiffAt 𝕜 k f f₀ l x) (hg : TendstoContDiffAt 𝕜 k g g₀ l (f₀ x)) :
    TendstoContDiffAt 𝕜 k (fun i ↦ g i ∘ f i) (g₀ ∘ f₀) l x := by
  have hE : ∀ᶠ p : ι × E in l ×ˢ 𝓝 x,
      ContDiffAt 𝕜 k (g p.1) (f p.1 p.2) ∧ ContDiffAt 𝕜 k (f p.1) p.2 := by
    filter_upwards [tendsto_fst.eventually hfg, tendsto_snd.eventually (hS.mem_nhds hx)]
      with p hp hy
    exact ⟨(hp.2.1 _ (hp.2.2 hy)).contDiffAt (hT.mem_nhds (hp.2.2 hy)),
      (hp.1 _ hy).contDiffAt (hS.mem_nhds hy)⟩
  exact hg.comp hf (hE.mono fun _ h ↦ h.1) (hE.mono fun _ h ↦ h.2)
    ((hg₀ _ (hM hx)).contDiffAt (hT.mem_nhds (hM hx)))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx))

private theorem tendsto_prod_on
    {𝕜 ι E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {l : Filter ι} {k : ℕ} {S : Set E} (hS : IsOpen S)
    {f : ι → E → F} {g : ι → E → G} {f₀ : E → F} {g₀ : E → G} {x : E} (hx : x ∈ S)
    (hf₀ : ContDiffOn 𝕜 k f₀ S) (hg₀ : ContDiffOn 𝕜 k g₀ S)
    (hf : ∀ᶠ i in l, ContDiffOn 𝕜 k (f i) S) (hg : ∀ᶠ i in l, ContDiffOn 𝕜 k (g i) S)
    (hfJ : TendstoContDiffAt 𝕜 k f f₀ l x) (hgJ : TendstoContDiffAt 𝕜 k g g₀ l x) :
    TendstoContDiffAt 𝕜 k (fun i y ↦ (f i y, g i y)) (fun y ↦ (f₀ y, g₀ y)) l x := by
  have hSx : ∀ᶠ q : ι × E in l ×ˢ 𝓝 x, q.2 ∈ S := tendsto_snd.eventually (hS.mem_nhds hx)
  exact hfJ.prodMk hgJ
    ((hSx.and (tendsto_fst.eventually hf)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hSx.and (tendsto_fst.eventually hg)).mono fun q h ↦ (h.2 _ h.1).contDiffAt (hS.mem_nhds h.1))
    ((hf₀ _ hx).contDiffAt (hS.mem_nhds hx)) ((hg₀ _ hx).contDiffAt (hS.mem_nhds hx))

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
  have hFrame := tendsto_comp_on hS hT hx (he₀.of_le hle) hr₀' hM₀
    ((hE.and hr).mono fun _ hi ↦ ⟨hi.1.1.of_le hle, hi.2, hi.1.2.2.1⟩)
    (hF.of_le hle') (tendsto_fderiv_family hR)
  have hField := tendsto_comp_on hS hT hx (he₀.of_le hle) hf₀ hM₀
    (hE.mono fun _ hi ↦ ⟨hi.1.of_le hle, hi.2.2.2, hi.2.2.1⟩) (hF.of_le hle') hf
  have hOnFrame := (hE.and hr).mono fun _ hi ↦ hi.2.comp (hi.1.1.of_le hle) hi.1.2.2.1
  have hOnField := hE.mono fun _ hi ↦ hi.2.2.2.comp (hi.1.of_le hle) hi.2.2.1
  have hCField := hf₀.comp (he₀.of_le hle) hM₀
  exact tendsto_prod_on hS hx (hr₀'.comp (he₀.of_le hle) hM₀) (hCField.prodMk hd₀)
    hOnFrame ((hOnField.and hd).mono fun _ hi ↦ hi.1.prodMk hi.2)
    hFrame (tendsto_prod_on hS hx hCField hd₀ hOnField hd hField (tendsto_fderiv_family hF))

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
    let pulled := fun (c : OpenPartialHomeomorph E F) (g : F → (F →L[𝕜] F) × F × F) (x : E) ↦
      (c.pullbackEnd (Prod.fst ∘ g) x, VectorField.pullback 𝕜 c (fun y ↦ (g y).2.1) x,
        VectorField.pullback 𝕜 c (fun y ↦ (g y).2.2) x)
    ContDiffOn 𝕜 m (pulled e₀ f₀) S ∧
      (∀ᶠ i in l, ContDiffOn 𝕜 m (pulled (e i) (f i)) S) ∧
      ∀ x ∈ S, TendstoContDiffAt 𝕜 m (fun i ↦ pulled (e i) (f i)) (pulled e₀ f₀) l x := by
  intro pulled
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
  have hCompose := tendsto_comp_on hS isOpen_univ hx hI₀ hAs.contDiffOn (mapsTo_univ _ _)
    (hI.mono fun _ hi ↦ ⟨hi, hAs.contDiffOn, mapsTo_univ _ _⟩) hConv
    (hAs.contDiffAt.tendstoContDiffAt_const)
  exact hCompose.congr_of_eqOn (hS.mem_nhds hx) hEqE hEq₀

end OpenPartialHomeomorph
