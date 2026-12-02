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

On a common open window `S` in the sources of moving local diffeomorphisms `e i → e₀`,
convergence of the chart and inverse derivatives through order `m+1` and of a field through
order `m` gives convergence through order `m` of the pulled-back field. For an endomorphism field
`J` the pullback at `x` is `D(e⁻¹)_{e x} ∘ J(e x) ∘ De_x` (`OpenPartialHomeomorph.pullbackEnd`),
and for a vector field `X` it is `D(e⁻¹)_{e x} X(e x)` (`VectorField.pullback`). Several pulled-back
fields converge jointly by `TauCeti.TendstoContDiffAt.prodMk_of_contDiffOn`.

## Main results

* `TauCeti.contDiffOn_and_tendstoContDiffAt_pullbackEnd`: the pulled-back endomorphism fields.
* `TauCeti.contDiffOn_and_tendstoContDiffAt_vectorFieldPullback`: the pulled-back vector fields.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 ι E F G H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {l : Filter ι} {m : ℕ} {S : Set E} {T : Set F}

variable (𝕜) in
/-- The data from which a pulled-back field at `x` is assembled: the inverse chart derivative at
`e x`, the field at `e x` and the chart derivative at `x`. -/
private def pullbackIngredients (e : OpenPartialHomeomorph E F) (g : F → G) (x : E) :
    (F →L[𝕜] E) × G × (E →L[𝕜] F) :=
  (fderiv 𝕜 e.symm (e x), g (e x), fderiv 𝕜 e x)

private theorem contDiffOn_pullbackIngredients {e : OpenPartialHomeomorph E F} {g : F → G}
    (hS : IsOpen S) (hT : IsOpen T)
    (he : ContDiffOn 𝕜 (m + 1 : ℕ) e S) (hr : ContDiffOn 𝕜 (m + 1 : ℕ) e.symm T)
    (hM : MapsTo e S T) (hg : ContDiffOn 𝕜 m g T) :
    ContDiffOn 𝕜 m (pullbackIngredients 𝕜 e g) S := by
  have hle : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hD : ContDiffOn 𝕜 m (fderiv 𝕜 e) S := he.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hR : ContDiffOn 𝕜 m (fderiv 𝕜 e.symm) T := hr.fderiv_of_isOpen hT (by exact_mod_cast le_rfl)
  exact (hR.comp (he.of_le hle) hM).prodMk ((hg.comp (he.of_le hle) hM).prodMk hD)

private theorem tendsto_pullbackIngredients
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {g : ι → F → G} {g₀ : F → G} (hS : IsOpen S) (hT : IsOpen T) {x : E} (hx : x ∈ S)
    (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S) (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T)
    (hM₀ : MapsTo e₀ S T) (hg₀ : ContDiffOn 𝕜 m g₀ T)
    (he : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S)
    (hr : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T)
    (hM : ∀ᶠ i in l, MapsTo (e i) S T) (hg : ∀ᶠ i in l, ContDiffOn 𝕜 m (g i) T)
    (hF : TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l (e₀ x))
    (hgc : TendstoContDiffAt 𝕜 m g g₀ l (e₀ x)) :
    TendstoContDiffAt 𝕜 m (fun i ↦ pullbackIngredients 𝕜 (e i) (g i))
      (pullbackIngredients 𝕜 e₀ g₀) l x := by
  have hle : (m : ℕ∞ω) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hle' : (m : ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
  have hsucc : (m : ℕ∞) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast le_rfl
  have hd : ∀ᶠ i in l, ContDiffOn 𝕜 m (fderiv 𝕜 (e i)) S :=
    he.mono fun _ hei ↦ hei.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hd₀ : ContDiffOn 𝕜 m (fderiv 𝕜 e₀) S := he₀.fderiv_of_isOpen hS (by exact_mod_cast le_rfl)
  have hdr : ∀ᶠ i in l, ContDiffOn 𝕜 m (fderiv 𝕜 (e i).symm) T :=
    hr.mono fun _ hri ↦ hri.fderiv_of_isOpen hT (by exact_mod_cast le_rfl)
  have hdr₀ : ContDiffOn 𝕜 m (fderiv 𝕜 e₀.symm) T := hr₀.fderiv_of_isOpen hT
    (by exact_mod_cast le_rfl)
  have he' : ∀ᶠ i in l, ContDiffOn 𝕜 m (e i) S := he.mono fun _ hei ↦ hei.of_le hle
  have hFrame := TendstoContDiffAt.comp_of_contDiffOn hS hT hx (he₀.of_le hle) hdr₀ hM₀
    (by filter_upwards [he', hdr, hM] with i hei hri hMi using ⟨hei, hri, hMi⟩)
    (hF.of_le hle') (hR.fderiv_right hsucc)
  have hField := TendstoContDiffAt.comp_of_contDiffOn hS hT hx (he₀.of_le hle) hg₀ hM₀
    (by filter_upwards [he', hg, hM] with i hei hgi hMi using ⟨hei, hgi, hMi⟩)
    (hF.of_le hle') hgc
  have hOnFrame : ∀ᶠ i in l, ContDiffOn 𝕜 m (fderiv 𝕜 (e i).symm ∘ e i) S := by
    filter_upwards [he', hdr, hM] with i hei hri hMi using hri.comp hei hMi
  have hOnField : ∀ᶠ i in l, ContDiffOn 𝕜 m (g i ∘ e i) S := by
    filter_upwards [he', hg, hM] with i hei hgi hMi using hgi.comp hei hMi
  have hCField := hg₀.comp (he₀.of_le hle) hM₀
  exact TendstoContDiffAt.prodMk_of_contDiffOn hS hx (hdr₀.comp (he₀.of_le hle) hM₀)
    (hCField.prodMk hd₀) hOnFrame
    (by filter_upwards [hOnField, hd] with i hgi hdi using hgi.prodMk hdi)
    hFrame (TendstoContDiffAt.prodMk_of_contDiffOn hS hx hCField hd₀ hOnField hd hField
      (hF.fderiv_right hsucc))

/-- The common argument for pulled-back fields: fields `f i → f₀` that agree on `S` with a smooth
function `A` of the pullback ingredients converge in `C^m` on `S`. -/
private theorem contDiffOn_and_tendstoContDiffAt_of_eqOn
    {A : (F →L[𝕜] E) × G × (E →L[𝕜] F) → H} (hA : ContDiff 𝕜 m A)
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {g : ι → F → G} {g₀ : F → G} {f : ι → E → H} {f₀ : E → H} (hS : IsOpen S) (hT : IsOpen T)
    (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S)
    (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T) (hM₀ : MapsTo e₀ S T) (hg₀ : ContDiffOn 𝕜 m g₀ T)
    (he : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S)
    (hr : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T)
    (hM : ∀ᶠ i in l, MapsTo (e i) S T) (hg : ∀ᶠ i in l, ContDiffOn 𝕜 m (g i) T)
    (hF : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l (e₀ x))
    (hgc : ∀ x ∈ S, TendstoContDiffAt 𝕜 m g g₀ l (e₀ x))
    (hEq₀ : EqOn (A ∘ pullbackIngredients 𝕜 e₀ g₀) f₀ S)
    (hEq : ∀ᶠ i in l, EqOn (A ∘ pullbackIngredients 𝕜 (e i) (g i)) (f i) S) :
    ContDiffOn 𝕜 m f₀ S ∧ (∀ᶠ i in l, ContDiffOn 𝕜 m (f i) S) ∧
      ∀ x ∈ S, TendstoContDiffAt 𝕜 m f f₀ l x := by
  have hI₀ := contDiffOn_pullbackIngredients hS hT he₀ hr₀ hM₀ hg₀
  have hI : ∀ᶠ i in l, ContDiffOn 𝕜 m (pullbackIngredients 𝕜 (e i) (g i)) S := by
    filter_upwards [he, hr, hM, hg] with i hei hri hMi hgi
      using contDiffOn_pullbackIngredients hS hT hei hri hMi hgi
  refine ⟨(hA.comp_contDiffOn hI₀).congr hEq₀.symm, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [hI, hEq] with i hIi hEqi using (hA.comp_contDiffOn hIi).congr hEqi.symm
  have hConv := tendsto_pullbackIngredients hS hT hx he₀ hr₀ hM₀ hg₀ he hr hM hg (hF x hx)
    (hR x hx) (hgc x hx)
  have hCompose := TendstoContDiffAt.comp_of_contDiffOn hS isOpen_univ hx hI₀ hA.contDiffOn
    (mapsTo_univ _ _) (hI.mono fun _ hIi ↦ ⟨hIi, hA.contDiffOn, mapsTo_univ _ _⟩) hConv
    hA.contDiffAt.tendstoContDiffAt_const
  exact hCompose.congr_of_eqOn (hS.mem_nhds hx) hEq hEq₀

/-- **Pulled-back endomorphism fields converge in moving charts.** On an open window `S` mapped by
local diffeomorphisms `e i → e₀` into an open set `T` (not necessarily inside their sources: the
pullback is defined pointwise from the derivatives), `C^(m+1)` convergence
of the charts at the points of `S` and of their inverses at the image points, together with `C^m`
convergence of endomorphism fields `J i → J₀` at the image points, gives `C^m` regularity on `S`
of the limit pullback and eventually of each pullback, and `C^m` convergence of the pullbacks at
every point of `S`. -/
theorem contDiffOn_and_tendstoContDiffAt_pullbackEnd
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {J : ι → F → F →L[𝕜] F} {J₀ : F → F →L[𝕜] F} (hS : IsOpen S) (hT : IsOpen T)
    (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S)
    (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T) (hM₀ : MapsTo e₀ S T) (hJ₀ : ContDiffOn 𝕜 m J₀ T)
    (he : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S)
    (hr : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T)
    (hM : ∀ᶠ i in l, MapsTo (e i) S T) (hJ : ∀ᶠ i in l, ContDiffOn 𝕜 m (J i) T)
    (hF : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l (e₀ x))
    (hJc : ∀ x ∈ S, TendstoContDiffAt 𝕜 m J J₀ l (e₀ x)) :
    ContDiffOn 𝕜 m (e₀.pullbackEnd J₀) S ∧ (∀ᶠ i in l, ContDiffOn 𝕜 m ((e i).pullbackEnd (J i)) S) ∧
      ∀ x ∈ S, TendstoContDiffAt 𝕜 m (fun i ↦ (e i).pullbackEnd (J i)) (e₀.pullbackEnd J₀) l x :=
  contDiffOn_and_tendstoContDiffAt_of_eqOn (f := fun i ↦ (e i).pullbackEnd (J i))
    (A := fun d : (F →L[𝕜] E) × (F →L[𝕜] F) × (E →L[𝕜] F) ↦ d.1.comp (d.2.1.comp d.2.2))
    (by fun_prop)
    hS hT he₀ hr₀ hM₀ hJ₀ he hr hM hJ hF hR hJc
    (fun x _ ↦ (e₀.pullbackEnd_def J₀ x).symm)
    (.of_forall fun i x _ ↦ ((e i).pullbackEnd_def (J i) x).symm)

/-- **Pulled-back vector fields converge in moving charts.** On an open window `S` in the sources
of local diffeomorphisms `e i → e₀`, with images in an open set `T`, `C^(m+1)` convergence of the
charts at the points of `S` and of their inverses at the image points, together with `C^m`
convergence of vector fields `X i → X₀` at the image points, gives `C^m` regularity on `S` of the
limit pullback and eventually of each pullback, and `C^m` convergence of the pullbacks at every
point of `S`. -/
theorem contDiffOn_and_tendstoContDiffAt_vectorFieldPullback
    {e : ι → OpenPartialHomeomorph E F} {e₀ : OpenPartialHomeomorph E F}
    {X : ι → F → F} {X₀ : F → F} (hS : IsOpen S) (hT : IsOpen T)
    (hSub₀ : S ⊆ e₀.source) (he₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀ S)
    (hr₀ : ContDiffOn 𝕜 (m + 1 : ℕ) e₀.symm T) (hM₀ : MapsTo e₀ S T) (hX₀ : ContDiffOn 𝕜 m X₀ T)
    (hSub : ∀ᶠ i in l, S ⊆ (e i).source) (he : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i) S)
    (hr : ∀ᶠ i in l, ContDiffOn 𝕜 (m + 1 : ℕ) (e i).symm T)
    (hM : ∀ᶠ i in l, MapsTo (e i) S T) (hX : ∀ᶠ i in l, ContDiffOn 𝕜 m (X i) T)
    (hF : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i)) e₀ l x)
    (hR : ∀ x ∈ S, TendstoContDiffAt 𝕜 (m + 1 : ℕ) (fun i ↦ ⇑(e i).symm) e₀.symm l (e₀ x))
    (hXc : ∀ x ∈ S, TendstoContDiffAt 𝕜 m X X₀ l (e₀ x)) :
    ContDiffOn 𝕜 m (VectorField.pullback 𝕜 e₀ X₀) S ∧
      (∀ᶠ i in l, ContDiffOn 𝕜 m (VectorField.pullback 𝕜 (e i) (X i)) S) ∧
      ∀ x ∈ S, TendstoContDiffAt 𝕜 m (fun i ↦ VectorField.pullback 𝕜 (e i) (X i))
        (VectorField.pullback 𝕜 e₀ X₀) l x := by
  have hn : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  -- On `S`, the pullback of a vector field is the frame applied to the transported field.
  have hP (c : OpenPartialHomeomorph E F) (X' : F → F) (hc : S ⊆ c.source)
      (hce : ContDiffOn 𝕜 (m + 1 : ℕ) c S) (hcr : ContDiffOn 𝕜 (m + 1 : ℕ) c.symm T)
      (hcM : MapsTo c S T) :
      EqOn ((fun d ↦ d.1 d.2.1) ∘ pullbackIngredients 𝕜 c X') (VectorField.pullback 𝕜 c X') S :=
    fun x hx ↦ (c.vectorFieldPullback_apply X' (hc hx)
      ((hce.differentiableOn hn).differentiableAt (hS.mem_nhds hx))
      ((hcr.differentiableOn hn).differentiableAt (hT.mem_nhds (hcM hx)))).symm
  exact contDiffOn_and_tendstoContDiffAt_of_eqOn (f := fun i ↦ VectorField.pullback 𝕜 (e i) (X i))
    (A := fun d ↦ d.1 d.2.1) (by fun_prop)
    hS hT he₀ hr₀ hM₀ hX₀ he hr hM hX hF hR hXc (hP e₀ X₀ hSub₀ he₀ hr₀ hM₀)
    (by filter_upwards [hSub, he, hr, hM] with i hSi hei hri hMi using hP _ _ hSi hei hri hMi)

end TauCeti
