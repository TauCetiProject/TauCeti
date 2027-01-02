/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Tower
import TauCeti.CategoryTheory.Subobject.Limits
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The edge of the spectral sequence of an exact couple

The map `j : D x ⟶ E y` lands in the infinite cycles, hence induces a comparison
`coker i ⟶ E∞ y`. If no differential enters `y`, the comparison is monic and
the composite of the edge map with the inclusion into the first page is `j`.
If the intersection of the images of the iterates of `i` ending at the target of
`k : E y ⟶ D z` is zero, the comparison is epic. These are local hypotheses at
a single bidegree, without a convergence assumption on the full spectral sequence.
-/

public noncomputable section

open CategoryTheory Category Limits

namespace TauCeti.ExactCouple

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {κ : Type*} [AddCommGroup κ]
  {a b c : κ} (X : ExactCouple C a b c) {w x y z : κ}

/-- If the possible sources of differentials into `y` vanish on the first page,
no differential enters `y` on any page. -/
theorem dTo_eq_zero_of_isZero
    (hy : ∀ (r : ℤ), 1 ≤ r → IsZero (X.E (y - (c + b - (r - 1) • a))))
    (r : ℤ) (hr : 1 ≤ r) : (X.spectralSequence.page r hr).dTo y = 0 := by
  rw [HomologicalComplex.dTo_eq_zero_iff]
  intro t
  by_cases ht : t + (c + b - (r - 1) • a) = y
  · obtain rfl := eq_sub_of_add_eq ht
    exact (X.isZero_spectralSequence_page_X r hr (hy r hr)).eq_of_src _ _
  · exact (X.spectralSequence.page r hr).shape _ _ ht

variable [X.spectralSequence.HasInfiniteCyclesAt y]

/-- Every element of the image of `j` is an infinite cycle. -/
theorem imageSubobject_j_le_infiniteCycles (h : x + b = y) :
    imageSubobject (X.j h) ≤ X.spectralSequence.infiniteCycles y := by
  refine (X.spectralSequence.le_infiniteCycles_iff y).mpr fun r hr ↦
    (imageSubobject_le_iff_factors _ _).mpr ?_
  have hh := X.factors_spectralSequence_cyclesSubobject_comp_j hr h (𝟙 _)
  erw [id_comp] at hh
  exact hh

/-- The infinite cycles are precisely the image of `j` when the intersection of the images
of the iterates of `i` at the target of `k` is zero. -/
theorem infiniteCycles_eq_imageSubobject_j (h : x + b = y) (hz : y + c = z)
    (hs : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) ⊥) :
    X.spectralSequence.infiniteCycles y = imageSubobject (X.j h) := by
  rw [X.spectralSequence_infiniteCycles hz hs, Subobject.pullback_bot]
  exact ((ShortComplex.exact_iff_image_eq_kernel _).mp (X.exact_jk h hz)).symm

variable [X.spectralSequence.HasInfiniteBoundariesAt y]

/-- The map from `D` into the infinite cycles of the spectral sequence. -/
def toLimitCycles (h : x + b = y) : X.D x ⟶ (X.spectralSequence.limitPagePresentation y).Z :=
  (X.spectralSequence.limitPagePresentation y).Z.factorThru (X.j h)
    (by
      rw [SpectralSequence.limitPagePresentation_Z]
      exact (imageSubobject_le_iff_factors (X.j h) _).mp (X.imageSubobject_j_le_infiniteCycles h))

@[reassoc (attr := simp)]
theorem toLimitCycles_arrow (h : x + b = y) :
    X.toLimitCycles h ≫ (X.spectralSequence.limitPagePresentation y).Z.arrow = X.j h :=
  Subobject.factorThru_arrow _ _ _

@[reassoc (attr := simp)]
theorem i_toLimitCycles (hw : w + a = x) (h : x + b = y) :
    X.i hw ≫ X.toLimitCycles h = 0 := by
  rw [← cancel_mono (X.spectralSequence.limitPagePresentation y).Z.arrow, assoc,
    toLimitCycles_arrow, zero_comp]
  exact X.i_comp_j hw h

/-- Under the same intersection hypothesis the comparison onto infinite cycles is epic. -/
theorem epi_toLimitCycles (h : x + b = y) (hz : y + c = z)
    (hs : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) ⊥) :
    Epi (X.toLimitCycles h) := by
  have hk : (X.spectralSequence.limitPagePresentation y).Z.arrow ≫ X.k hz = 0 := by
    rw [SpectralSequence.limitPagePresentation_Z, X.spectralSequence_infiniteCycles hz hs,
      Subobject.pullback_bot]
    exact kernelSubobject_arrow_comp _
  rw [epi_iff_surjective_up_to_refinements]
  intro A u
  obtain ⟨A', π, hπ, f, hf⟩ := (X.exact_jk h hz).exact_up_to_refinements
    (u ≫ (X.spectralSequence.limitPagePresentation y).Z.arrow) (by
      dsimp
      erw [assoc, hk, comp_zero])
  refine ⟨A', π, hπ, f, ?_⟩
  rw [← cancel_mono (X.spectralSequence.limitPagePresentation y).Z.arrow, assoc, assoc,
    toLimitCycles_arrow]
  exact hf

/-- The edge morphism, defined as `j` with values in infinite cycles, followed by the
quotient by infinite boundaries. -/
def edge (h : x + b = y) : X.D x ⟶ X.spectralSequence.limitPage y :=
  X.toLimitCycles h ≫ (X.spectralSequence.limitPagePresentation y).π

@[reassoc (attr := simp)]
theorem i_edge (hw : w + a = x) (h : x + b = y) : X.i hw ≫ X.edge h = 0 := by
  rw [edge, ← assoc, i_toLimitCycles, zero_comp]

/-- The edge map followed by the inclusion of the limit into page one recovers `j`. -/
@[reassoc (attr := simp)]
theorem edge_limitPageToPageX (h : x + b = y)
    (hy : ∀ (r : ℤ) (hr : 1 ≤ r), (X.spectralSequence.page r hr).dTo y = 0) :
    X.edge h ≫ X.spectralSequence.limitPageToPageX y hy = X.j h := by
  rw [edge, assoc, SpectralSequence.π_limitPageToPageX]
  exact X.toLimitCycles_arrow h

/-- The comparison from the cokernel of `i` to the limit page. -/
def cokernelToLimitPage (hw : w + a = x) (h : x + b = y) :
    cokernel (X.i hw) ⟶ X.spectralSequence.limitPage y :=
  cokernel.desc (X.i hw) (X.edge h) (X.i_edge hw h)

@[reassoc (attr := simp)]
theorem π_cokernelToLimitPage (hw : w + a = x) (h : x + b = y) :
    cokernel.π (X.i hw) ≫ X.cokernelToLimitPage hw h = X.edge h :=
  cokernel.π_desc _ _ _

/-- At a position without incoming differentials the kernel of the edge is the image of `i`. -/
theorem exact_i_edge (hw : w + a = x) (h : x + b = y)
    (hy : ∀ (r : ℤ) (hr : 1 ≤ r), (X.spectralSequence.page r hr).dTo y = 0) :
    (ShortComplex.mk _ _ (X.i_edge hw h)).Exact := by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  change imageSubobject (X.i hw) = kernelSubobject (X.edge h)
  refine ((ShortComplex.exact_iff_image_eq_kernel _).mp (X.exact_ij hw h)).trans ?_
  exact (congrArg (fun f ↦ kernelSubobject f)
      (X.edge_limitPageToPageX h hy).symm).trans
    (kernelSubobject_comp_mono _ (X.spectralSequence.limitPageToPageX y hy))

/-- The comparison is monic when no differential enters `y`. -/
theorem mono_cokernelToLimitPage (hw : w + a = x) (h : x + b = y)
    (hy : ∀ (r : ℤ) (hr : 1 ≤ r), (X.spectralSequence.page r hr).dTo y = 0) :
    Mono (X.cokernelToLimitPage hw h) :=
  (X.exact_i_edge hw h hy).mono_cokernelDesc

/-- The comparison is epic if the iterated images at the target of `k` intersect in zero. -/
theorem epi_cokernelToLimitPage (hw : w + a = x) (h : x + b = y) (hz : y + c = z)
    (hs : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) ⊥) :
    Epi (X.cokernelToLimitPage hw h) := by
  have := X.epi_toLimitCycles h hz hs
  have : Epi (X.edge h) := by unfold edge; infer_instance
  exact epi_of_epi_fac (X.π_cokernelToLimitPage hw h)

/-- The edge comparison is an isomorphism when no differential enters `y` and the iterated
images at the target of `k` intersect in zero. -/
theorem isIso_cokernelToLimitPage (hw : w + a = x) (h : x + b = y) (hz : y + c = z)
    (hy : ∀ (r : ℤ) (hr : 1 ≤ r), (X.spectralSequence.page r hr).dTo y = 0)
    (hs : IsGLB (Set.range fun n : ℕ ↦
      imageSubobject (X.iPow n (sub_add_cancel z (n • a)))) ⊥) :
    IsIso (X.cokernelToLimitPage hw h) := by
  have := X.mono_cokernelToLimitPage hw h hy
  have := X.epi_cokernelToLimitPage hw h hz hs
  exact isIso_of_mono_of_epi _

end TauCeti.ExactCouple

end
