/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Basic
public import TauCeti.Algebra.Homology.SpectralObject.Tower.FirstPage
public import TauCeti.Algebra.Homology.SpectralObject.Stabilization
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage

/-!
# Terminal cycles and boundaries of a spectral object

The endpoint differentials at bottom and top define cycles and boundaries in the initial
page. Their subquotient is the spectral object's `EInfty`. They bound the cycle and boundary
towers even if neither tower stabilizes.

The file also proves when the towers reach these bounds. The cycles equal the terminal cycles
once `H^{n+1}(⊥ ≤ i)` vanishes, and the boundaries equal the terminal boundaries once
`H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` is a monomorphism. Together these give a page from which the
spectral sequence stabilises at a position (`stabilisesAt_of_vanishing_of_mono`).

See the Stacks Project, Tags 012Q and 012V, for filtered complexes.
-/

public section

open CategoryTheory Limits ComposableArrows Subobject

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

local notation "E₂" => coreE₂Cohomological

/-- The short complex defining the terminal subquotient at a native E₂ position. -/
@[expose]
noncomputable def terminalShortComplex (pq : ℤ × ℤ) : ShortComplex C :=
  X.shortComplex (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
    (homOfLE (coe_le_coe_add_one pq.2))
    (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
    (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1)

/-- The initial page object equals the middle term of the terminal short complex. -/
noncomputable def terminalMiddleIso (pq : ℤ × ℤ) :
    ((X.spectralSequence E₂).page 2).X pq ≅ (X.terminalShortComplex pq).X₂ :=
  X.spectralSequenceFirstPageXIso E₂ pq pq.2 ((pq.2 + 1 : ℤ) : EInt) rfl rfl _ rfl

/-- The first map of the terminal short complex is the connecting map from the top endpoint. -/
theorem terminalShortComplex_f (pq : ℤ × ℤ) :
    (X.terminalShortComplex pq).f =
      X.δ (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
        (pq.1 + pq.2 - 1) (pq.1 + pq.2) := (rfl)

/-- The terminal middle isomorphism is the first-page identification of the spectral object. -/
theorem terminalMiddleIso_eq (pq : ℤ × ℤ) :
    X.terminalMiddleIso pq =
      X.spectralSequenceFirstPageXIso E₂ pq pq.2 ((pq.2 + 1 : ℤ) : EInt) rfl rfl
        (pq.1 + pq.2) rfl := (rfl)

/-- The terminal complex with its middle object expressed on the initial page. -/
private noncomputable def terminalPageComplex (pq : ℤ × ℤ) : ShortComplex C :=
  ShortComplex.mk ((X.terminalShortComplex pq).f ≫ (X.terminalMiddleIso pq).inv)
    ((X.terminalMiddleIso pq).hom ≫ (X.terminalShortComplex pq).g) (by simp)

private noncomputable def terminalPageComplexIso (pq : ℤ × ℤ) :
    X.terminalPageComplex pq ≅ X.terminalShortComplex pq :=
  ShortComplex.isoMk (Iso.refl _) (X.terminalMiddleIso pq) (Iso.refl _)
    (by simp [terminalPageComplex]) (by simp [terminalPageComplex])

/-- Terminal cycles are the kernel of the connecting map to the bottom endpoint. -/
noncomputable def terminalCycles (pq : ℤ × ℤ) : Subobject (((X.spectralSequence E₂).page 2).X pq) :=
  kernelSubobject ((X.terminalMiddleIso pq).hom ≫ (X.terminalShortComplex pq).g)

/-- The terminal cycle subobject is the endpoint kernel on the initial page. -/
theorem terminalCycles_eq_kernelSubobject (pq : ℤ × ℤ) :
    X.terminalCycles pq =
      kernelSubobject ((X.terminalMiddleIso pq).hom ≫ (X.terminalShortComplex pq).g) := (rfl)

/-- Terminal boundaries are the image of the connecting map from the top endpoint. -/
noncomputable def terminalBoundaries (pq : ℤ × ℤ) :
    Subobject (((X.spectralSequence E₂).page 2).X pq) :=
  imageSubobject ((X.terminalShortComplex pq).f ≫ (X.terminalMiddleIso pq).inv)

/-- The terminal boundary subobject is the endpoint image on the initial page. -/
theorem terminalBoundaries_eq_imageSubobject (pq : ℤ × ℤ) :
    X.terminalBoundaries pq =
      imageSubobject ((X.terminalShortComplex pq).f ≫ (X.terminalMiddleIso pq).inv) := (rfl)

/-- The terminal cycles and boundaries present the spectral object's endpoint term. -/
noncomputable def terminalPresentation (pq : ℤ × ℤ) :
    TauCeti.SubquotientPresentation (((X.spectralSequence E₂).page 2).X pq)
      (X.EInfty pq.2 (pq.1 + pq.2)) :=
  (X.terminalPageComplex pq).homologyPresentation.mapIso
    ((ShortComplex.homologyFunctor C).mapIso (X.terminalPageComplexIso pq))

@[simp]
theorem terminalPresentation_Z (pq : ℤ × ℤ) :
    (X.terminalPresentation pq).Z = X.terminalCycles pq := by
  rw [terminalPresentation, TauCeti.SubquotientPresentation.mapIso_Z,
    ShortComplex.homologyPresentation_Z]
  rfl

@[simp]
theorem terminalPresentation_B (pq : ℤ × ℤ) :
    (X.terminalPresentation pq).B = X.terminalBoundaries pq := by
  rw [terminalPresentation, TauCeti.SubquotientPresentation.mapIso_B,
    ShortComplex.homologyPresentation_B]
  rfl

/-- Terminal cycles lie in every finite stage of the cycle tower. -/
theorem terminalCycles_le_cyclesSubobject (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r) :
    X.terminalCycles pq ≤ (X.spectralSequence E₂).cyclesSubobject pq r hr :=
  X.kernelSubobject_δ_le_cyclesSubobject_spectralSequence E₂ pq r hr
    ⊥ pq.2 ((pq.2 + 1 : ℤ) : EInt) bot_le rfl rfl _ rfl

/-- Every finite stage of the boundary tower lies in the terminal boundaries. -/
theorem boundariesSubobject_le_terminalBoundaries (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r) :
    (X.spectralSequence E₂).boundariesSubobject pq r hr ≤ X.terminalBoundaries pq := by
  rw [X.boundariesSubobject_spectralSequence_eq_imageSubobject_δ E₂ pq r hr _ _ _
    rfl rfl rfl _ rfl, terminalBoundaries_eq_imageSubobject, terminalShortComplex_f,
    terminalMiddleIso_eq]
  dsimp only [coreE₂Cohomological_deg, coreE₂Cohomological_i₁, coreE₂Cohomological_i₂]
  let α : mk₁ (homOfLE (coreE₂Cohomological.le₂₃ r pq)) ⟶
      mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) :=
    homMk₁ (𝟙 _) (homOfLE le_top) (Subsingleton.elim _ _)
  have hnat := X.δ_naturality (homOfLE (coreE₂Cohomological.le₁₂ pq))
    (homOfLE (coreE₂Cohomological.le₂₃ r pq))
    (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE le_top) (𝟙 _) α
    (pq.1 + pq.2 - 1) (pq.1 + pq.2) (Subsingleton.elim _ _) (by omega)
  rw [Functor.map_id, Category.comp_id] at hnat
  simp only [← hnat, Category.assoc]
  exact imageSubobject_comp_le _ _

/-- Once the bottom endpoint maps injectively to the page's lower connecting target,
the finite-stage cycles are the terminal cycles. -/
theorem cyclesSubobject_eq_terminalCycles_of_bottom_vanishing (pq : ℤ × ℤ) (r : ℤ)
    (hr : 2 ≤ r)
    (h : IsZero ((X.H (pq.1 + pq.2 + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 - r + 2 : ℤ) : EInt)))))) :
    (X.spectralSequence E₂).cyclesSubobject pq r hr = X.terminalCycles pq := by
  rw [X.cyclesSubobject_spectralSequence_eq_kernelSubobject_δ E₂ pq r hr _ _ _
    rfl rfl rfl _ rfl, terminalCycles]
  let i : EInt := ((pq.2 - r + 2 : ℤ) : EInt)
  have hi : i ≤ (pq.2 : EInt) := by dsimp [i]; simp; omega
  let α := twoδ₁Toδ₀' (⊥ : EInt) i pq.2 bot_le hi
  have hm : Mono ((X.H (pq.1 + pq.2 + 1)).map α) := by
    apply (X.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ i)) (homOfLE hi)
      (homOfLE bot_le) (Subsingleton.elim _ _) (pq.1 + pq.2 + 1)).mono_g
    exact h.eq_of_src _ _
  have hnat := X.δ_naturality (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
    (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE hi) (homOfLE (coe_le_coe_add_one pq.2))
    α (𝟙 _) (pq.1 + pq.2) (pq.1 + pq.2 + 1) (Subsingleton.elim _ _) rfl
  rw [Functor.map_id, Category.id_comp] at hnat
  let d := (X.terminalMiddleIso pq).hom ≫ (X.terminalShortComplex pq).g
  have hd : (X.spectralSequenceFirstPageXIso E₂ pq _ _ rfl rfl _ rfl).hom ≫
      X.δ (homOfLE hi) (homOfLE (coe_le_coe_add_one pq.2))
        (pq.1 + pq.2) (pq.1 + pq.2 + 1) =
      d ≫ (X.H (pq.1 + pq.2 + 1)).map α :=
    (congrArg ((X.terminalMiddleIso pq).hom ≫ ·) hnat).trans (Category.assoc _ _ _).symm
  exact (congrArg (fun k ↦ kernelSubobject k) hd).trans
    (@kernelSubobject_comp_mono _ _ _ _ _ d _ _ ((X.H (pq.1 + pq.2 + 1)).map α) hm)

/-- Bottom vanishing at an integer index identifies all subsequent cycle stages beyond the
corresponding page bound with the terminal cycles. -/
theorem cyclesSubobject_eq_terminalCycles_of_vanishing_at (pq : ℤ × ℤ) {i r : ℤ}
    (hi : i ≤ pq.2) (hr : pq.2 - i + 2 ≤ r)
    (h : IsZero ((X.H (pq.1 + pq.2 + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt)))))) :
    (X.spectralSequence E₂).cyclesSubobject pq r (by omega) = X.terminalCycles pq := by
  have hr' : 2 ≤ pq.2 - i + 2 := by omega
  apply le_antisymm ?_ (X.terminalCycles_le_cyclesSubobject pq r (by omega))
  refine ((X.spectralSequence E₂).cyclesSubobject_anti pq hr' hr).trans_eq ?_
  apply X.cyclesSubobject_eq_terminalCycles_of_bottom_vanishing pq (pq.2 - i + 2) hr'
  have he : pq.2 - (pq.2 - i + 2) + 2 = i := by omega
  exact h.of_iso ((X.H _).mapIso (ComposableArrows.isoMk₁ (Iso.refl _)
    (eqToIso (congrArg (fun j : ℤ ↦ (j : EInt)) he)) (Subsingleton.elim _ _)))

/-- If `H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` is a monomorphism, then so is `H^n(i ≤ j) ⟶ H^n(i ≤ ⊤)` for
every `i ≤ j`. -/
theorem mono_H_map_twoδ₂Toδ₁'_of_mono (n : ℤ) {i j : EInt} (hij : i ≤ j)
    (h : Mono ((X.H n).map (twoδ₂Toδ₁' ⊥ j ⊤ bot_le le_top))) :
    Mono ((X.H n).map (twoδ₂Toδ₁' i j ⊤ hij le_top)) := by
  -- Both kernels are images of the connecting map from `H^{n-1}(j ≤ ⊤)`, and the second
  -- connecting map factors through the first.
  have hδ : X.δ (homOfLE (bot_le : (⊥ : EInt) ≤ j)) (homOfLE (le_top : j ≤ ⊤)) (n - 1) n = 0 :=
    (cancel_mono ((X.H n).map (twoδ₂Toδ₁' ⊥ j ⊤ bot_le le_top))).1 (by
      rw [zero_comp]
      exact X.zero₁ _ _ _ rfl (n - 1) n)
  let α : mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ j)) ⟶ mk₁ (homOfLE hij) :=
    homMk₁ (homOfLE bot_le) (𝟙 _) (Subsingleton.elim _ _)
  have hnat := X.δ_naturality (homOfLE (bot_le : (⊥ : EInt) ≤ j)) (homOfLE (le_top : j ≤ ⊤))
    (homOfLE hij) (homOfLE (le_top : j ≤ ⊤)) α (𝟙 _) (n - 1) n rfl
  rw [Functor.map_id, Category.id_comp, hδ, zero_comp] at hnat
  exact (X.exact₁ (homOfLE hij) (homOfLE (le_top : j ≤ ⊤)) _ rfl (n - 1) n).mono_g hnat

/-- **Boundary-side stabilization.** If `H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` is a monomorphism for an
integer `j ≥ q + 1`, where `n = p + q`, then the boundaries `B_r(p, q)` are the terminal
boundaries for every `r ≥ j - q + 1`. -/
theorem boundariesSubobject_eq_terminalBoundaries_of_mono (pq : ℤ × ℤ) {j r : ℤ}
    (hj : pq.2 + 1 ≤ j) (hr : j - pq.2 + 1 ≤ r)
    (h : Mono ((X.H (pq.1 + pq.2)).map
      (twoδ₂Toδ₁' ⊥ (j : EInt) ⊤ bot_le le_top))) :
    (X.spectralSequence E₂).boundariesSubobject pq r (by omega) = X.terminalBoundaries pq := by
  have hr' : 2 ≤ j - pq.2 + 1 := by omega
  refine le_antisymm (X.boundariesSubobject_le_terminalBoundaries pq r (by omega))
    (le_trans ?_ ((X.spectralSequence E₂).boundariesSubobject_mono pq hr' hr))
  have hj' : pq.2 + (j - pq.2 + 1) - 1 = j := by omega
  have h₁ : ((pq.2 + 1 : ℤ) : EInt) ≤ (j : EInt) := by simpa using hj
  have hm := X.mono_H_map_twoδ₂Toδ₁'_of_mono (pq.1 + pq.2) (i := (pq.2 : EInt))
    ((coe_le_coe_add_one pq.2).trans h₁) h
  rw [X.boundariesSubobject_spectralSequence_eq_kernelSubobject E₂ pq (j - pq.2 + 1) hr'
    pq.2 ((pq.2 + 1 : ℤ) : EInt) (j : EInt) rfl rfl (by simp [hj']) (pq.1 + pq.2) rfl,
    terminalBoundaries_eq_imageSubobject]
  refine le_kernelSubobject _ _ ?_
  rw [← cancel_mono ((X.H (pq.1 + pq.2)).map
    (twoδ₂Toδ₁' (pq.2 : EInt) (j : EInt) ⊤ ((coe_le_coe_add_one pq.2).trans h₁) le_top)),
    zero_comp, ← cancel_epi (factorThruImageSubobject
      ((X.terminalShortComplex pq).f ≫ (X.terminalMiddleIso pq).inv)), comp_zero]
  -- The codomain `(X.terminalShortComplex pq).X₂` of `terminalMiddleIso` is only definitionally
  -- the target of the first-page isomorphism, so `Iso.inv_hom_id_assoc` cannot rewrite the goal
  -- after `terminalMiddleIso_eq`; this states the cancellation with the goal's own objects.
  have e : ∀ {Z : C}
      (g : (X.H (pq.1 + pq.2)).obj (mk₁ (homOfLE (coe_le_coe_add_one pq.2))) ⟶ Z),
      (X.terminalMiddleIso pq).inv ≫ (X.spectralSequenceFirstPageXIso E₂ pq pq.2
        ((pq.2 + 1 : ℤ) : EInt) rfl rfl (pq.1 + pq.2) rfl).hom ≫ g = g := by
    intro Z g
    rw [terminalMiddleIso_eq]
    exact Iso.inv_hom_id_assoc _ _
  simp only [Category.assoc, imageSubobject_arrow_comp_assoc]
  rw [e, ← Functor.map_comp, terminalShortComplex_f]
  refine Eq.trans ?_ (X.zero₁ (homOfLE (coe_le_coe_add_one pq.2))
    (homOfLE (le_top : _ ≤ (⊤ : EInt))) _ rfl (pq.1 + pq.2 - 1) (pq.1 + pq.2) (by omega))
  -- Morphisms of arrows in a preorder are unique.
  congr 2

/-- **Boundary-side stabilization from vanishing.** If `H^{n-1}(j ≤ ⊤) = 0` for an integer
`j ≥ q + 1`, where `n = p + q`, then `B_r(p, q)` is the terminal boundaries for every
`r ≥ j - q + 1`. -/
theorem boundariesSubobject_eq_terminalBoundaries_of_top_vanishing (pq : ℤ × ℤ) {j r : ℤ}
    (hj : pq.2 + 1 ≤ j) (hr : j - pq.2 + 1 ≤ r)
    (h : IsZero ((X.H (pq.1 + pq.2 - 1)).obj
      (mk₁ (homOfLE (le_top : (j : EInt) ≤ ⊤))))) :
    (X.spectralSequence E₂).boundariesSubobject pq r (by omega) = X.terminalBoundaries pq :=
  X.boundariesSubobject_eq_terminalBoundaries_of_mono pq hj hr
    (X.mono_H_map_twoδ₂Toδ₁' (pq.1 + pq.2 - 1) (pq.1 + pq.2) (by omega) ⊥ j ⊤ bot_le le_top h)

/-- **Stabilization at a position.** If `H^{n+1}(⊥ ≤ i) = 0` for an integer `i ≤ q` and
`H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)` is a monomorphism for an integer `j ≥ q + 1`, where `n = p + q`,
then the spectral sequence stabilises at `(p, q)` from the page `max (q - i + 2) (j - q + 1)`. -/
theorem stabilisesAt_of_vanishing_of_mono (pq : ℤ × ℤ) {i j : ℤ} (hi : i ≤ pq.2)
    (hj : pq.2 + 1 ≤ j)
    (hZ : IsZero ((X.H (pq.1 + pq.2 + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))))
    (hB : Mono ((X.H (pq.1 + pq.2)).map
      (twoδ₂Toδ₁' ⊥ (j : EInt) ⊤ bot_le le_top))) :
    (X.spectralSequence E₂).StabilisesAt pq (max (pq.2 - i + 2) (j - pq.2 + 1)) (by omega) := by
  rw [SpectralSequence.stabilisesAt_iff_const_cyclesSubobject_and_boundariesSubobject
    (hs := by omega)]
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [X.cyclesSubobject_eq_terminalCycles_of_vanishing_at pq hi (by omega) hZ,
      X.cyclesSubobject_eq_terminalCycles_of_vanishing_at pq hi (by omega) hZ]
  · rw [X.boundariesSubobject_eq_terminalBoundaries_of_mono pq hj (by omega) hB,
      X.boundariesSubobject_eq_terminalBoundaries_of_mono pq hj (by omega) hB]

/-- Terminal cycles bound the infinite cycles from below. -/
theorem terminalCycles_le_infiniteCycles (pq : ℤ × ℤ)
    [(X.spectralSequence E₂).HasInfiniteCyclesAt pq] :
    X.terminalCycles pq ≤ (X.spectralSequence E₂).infiniteCycles pq :=
  ((X.spectralSequence E₂).le_infiniteCycles_iff pq).2
    fun r hr ↦ X.terminalCycles_le_cyclesSubobject pq r hr

/-- Terminal boundaries bound the infinite boundaries from above. -/
theorem infiniteBoundaries_le_terminalBoundaries (pq : ℤ × ℤ)
    [(X.spectralSequence E₂).HasInfiniteBoundariesAt pq] :
    (X.spectralSequence E₂).infiniteBoundaries pq ≤ X.terminalBoundaries pq :=
  ((X.spectralSequence E₂).infiniteBoundaries_le_iff pq).2
    fun r hr ↦ X.boundariesSubobject_le_terminalBoundaries pq r hr

section Comparison

variable (pq : ℤ × ℤ) [(X.spectralSequence E₂).HasLimitPageAt pq]

local notation "L" => (SpectralSequence.limitPage (X.spectralSequence E₂) pq)
local notation "P" => (SpectralSequence.limitPagePresentation (X.spectralSequence E₂) pq)
local notation "Q" => (terminalPresentation X pq)

private theorem limit_B_le_terminal_B : (P).B ≤ (Q).B := by
  rw [SpectralSequence.limitPagePresentation_B, terminalPresentation_B]
  exact X.infiniteBoundaries_le_terminalBoundaries pq

private theorem terminal_Z_le_limit_Z : (Q).Z ≤ (P).Z := by
  rw [SpectralSequence.limitPagePresentation_Z, terminalPresentation_Z]
  exact X.terminalCycles_le_infiniteCycles pq

/-- Terminal cycles, modulo the infinite boundaries, as a subobject of the limit page. -/
noncomputable def terminalCyclesInLimitPage : Subobject L :=
  (P).image (Q).Z

/-- The terminal cycle subobject on the limit page is the image of the endpoint cycles. -/
theorem terminalCyclesInLimitPage_eq_image :
    X.terminalCyclesInLimitPage pq = (P).image (Q).Z := (rfl)

/-- Terminal boundaries, modulo the infinite boundaries, as a subobject of the limit page. -/
noncomputable def terminalBoundariesInLimitPage : Subobject L :=
  (P).image (Q).B

/-- The terminal boundary subobject on the limit page is the image of the endpoint boundaries. -/
theorem terminalBoundariesInLimitPage_eq_image :
    X.terminalBoundariesInLimitPage pq = (P).image (Q).B := (rfl)

/-- The terminal boundary subobject lies in the terminal cycle subobject of the limit page. -/
theorem terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage :
    X.terminalBoundariesInLimitPage pq ≤ X.terminalCyclesInLimitPage pq :=
  (P).image_monotone (Q).le

/-- The terminal term is the quotient of terminal cycles in the limit page by terminal
boundaries in the limit page. -/
noncomputable def terminalQuotientIsoEInfty :
    cokernel (ofLE _ _ (X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq)) ≅
      X.EInfty pq.2 (pq.1 + pq.2) :=
  let h := X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq
  ((P).subquotient _ _ h).isoOfEq Q
    (((P).subquotient_B _ _ h).trans ((P).preimage_image (X.limit_B_le_terminal_B pq)
      ((Q).le.trans (X.terminal_Z_le_limit_Z pq))))
    (((P).subquotient_Z _ _ h).trans ((P).preimage_image ((X.limit_B_le_terminal_B pq).trans (Q).le)
      (X.terminal_Z_le_limit_Z pq)))

/-- Canonical projection from terminal cycles modulo infinite boundaries to the endpoint term. -/
noncomputable def terminalCyclesToEInfty :
    (X.terminalCyclesInLimitPage pq : C) ⟶ X.EInfty pq.2 (pq.1 + pq.2) :=
  cokernel.π (ofLE _ _ (X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq)) ≫
    (X.terminalQuotientIsoEInfty pq).hom

/-- The terminal projection factors through the cokernel of the boundary inclusion. -/
theorem terminalCyclesToEInfty_eq_cokernel_π_comp :
    X.terminalCyclesToEInfty pq =
      cokernel.π (ofLE _ _ (X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq)) ≫
        (X.terminalQuotientIsoEInfty pq).hom := by
  rw [terminalCyclesToEInfty]

/-- The kernel of the terminal projection is the terminal boundary inclusion. -/
theorem kernelSubobject_terminalCyclesToEInfty :
    kernelSubobject (X.terminalCyclesToEInfty pq) =
      Subobject.mk
        (ofLE _ _ (X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq)) := by
  rw [terminalCyclesToEInfty_eq_cokernel_π_comp, kernelSubobject_comp_mono,
    kernelSubobject_cokernel_π_of_isNormalMonoCategory]

instance : Epi (X.terminalCyclesToEInfty pq) := by
  unfold terminalCyclesToEInfty
  infer_instance

/-- The canonical inclusion of terminal cycles is an isomorphism exactly when the
terminal cycles coincide with the infinite cycles. -/
theorem isIso_terminalCyclesInLimitPage_arrow_iff :
    IsIso (X.terminalCyclesInLimitPage pq).arrow ↔
      X.terminalCycles pq = (X.spectralSequence E₂).infiniteCycles pq := by
  rw [Subobject.isIso_arrow_iff_eq_top]
  have hpre := (P).preimage_image ((X.limit_B_le_terminal_B pq).trans (Q).le)
    (X.terminal_Z_le_limit_Z pq)
  rw [terminalCyclesInLimitPage_eq_image, ← (P).preimage_eq_Z_iff, hpre, terminalPresentation_Z,
    SpectralSequence.limitPagePresentation_Z]

/-- The terminal projection is an isomorphism exactly when all terminal boundaries are
infinite boundaries. -/
theorem isIso_terminalCyclesToEInfty_iff :
    IsIso (X.terminalCyclesToEInfty pq) ↔
      X.terminalBoundaries pq = (X.spectralSequence E₂).infiniteBoundaries pq := by
  have hpre := (P).preimage_image (X.limit_B_le_terminal_B pq)
    ((Q).le.trans (X.terminal_Z_le_limit_Z pq))
  let i := ofLE _ _ (X.terminalBoundariesInLimitPage_le_terminalCyclesInLimitPage pq)
  have hz : IsIso (cokernel.π i) ↔ i = 0 := by
    refine ⟨fun h ↦ by_contra fun hne ↦ cokernel_not_iso_of_ne_zero hne h, ?_⟩
    rintro hi
    subst i
    rw [hi]
    infer_instance
  rw [terminalCyclesToEInfty_eq_cokernel_π_comp, isIso_comp_right_iff]
  -- The cokernel in the factorization is formed from the inclusion abbreviated by `i`.
  change IsIso (cokernel.π i) ↔ _
  rw [hz, ← Subobject.mk_eq_bot_iff_zero]
  have hb : Subobject.mk i = ⊥ ↔ X.terminalBoundariesInLimitPage pq = ⊥ := by
    let m := (X.terminalCyclesInLimitPage pq).arrow
    rw [← (Subobject.map_obj_injective m).eq_iff]
    simp [m, i, Subobject.map_mk, Subobject.ofLE_arrow, Subobject.map_bot]
  rw [hb]
  rw [terminalBoundariesInLimitPage_eq_image, ← (P).preimage_eq_B_iff, hpre, terminalPresentation_B,
    SpectralSequence.limitPagePresentation_B]

/-- If both endpoint subobjects coincide with the corresponding infinite subobjects, the
spectral sequence limit is canonically isomorphic to the spectral object's terminal term. -/
noncomputable def limitPageIsoEInfty
    (hZ : X.terminalCycles pq = (X.spectralSequence E₂).infiniteCycles pq)
    (hB : X.terminalBoundaries pq = (X.spectralSequence E₂).infiniteBoundaries pq) :
    L ≅ X.EInfty pq.2 (pq.1 + pq.2) := by
  haveI := (X.isIso_terminalCyclesInLimitPage_arrow_iff pq).2 hZ
  haveI := (X.isIso_terminalCyclesToEInfty_iff pq).2 hB
  exact (asIso (X.terminalCyclesInLimitPage pq).arrow).symm ≪≫
    asIso (X.terminalCyclesToEInfty pq)

/-- On terminal cycles the comparison with the limit page agrees with the terminal projection. -/
@[reassoc (attr := simp)]
theorem terminalCyclesInLimitPage_arrow_limitPageIsoEInfty_hom
    (hZ : X.terminalCycles pq = (X.spectralSequence E₂).infiniteCycles pq)
    (hB : X.terminalBoundaries pq = (X.spectralSequence E₂).infiniteBoundaries pq) :
    (X.terminalCyclesInLimitPage pq).arrow ≫ (X.limitPageIsoEInfty pq hZ hB).hom =
      X.terminalCyclesToEInfty pq := by
  have := (X.isIso_terminalCyclesInLimitPage_arrow_iff pq).2 hZ
  simp [limitPageIsoEInfty]

end Comparison

end CategoryTheory.Abelian.SpectralObject
