/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Handle.Basic
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.Deformation

/-!
# Infinitesimal restriction across a one-handle

In a one-handle normal form the incoming holonomies `x` extend to the outgoing tuple
`Fin.snoc x (C, 1)`. A deformation of the handle consists of a cocycle at `x` and an arbitrary
variation of `C`; the variation of the last holonomy is zero. Quotienting these deformations by
infinitesimal simultaneous conjugation gives the first deformation cohomology of the handle.

Restriction to the outgoing surface is injective on this cohomology. For a primitive twist its
dimension is `(2g - 1)(r² - 1)`, half the sum of the dimensions of the first deformation
cohomologies of the two ends. These are linear statements about the holonomy model; they provide
the deformation calculation for the elementary correspondence, without asserting a smooth or
symplectic structure on the orbit space.

## References

* K. Wehrheim and C. T. Woodward, *Floer field theory for coprime rank and degree*,
  arXiv:1601.04924, Lemmas 3.4.4 and 3.4.5.
-/

public section

noncomputable section

open Matrix Module

namespace TauCeti

variable {r g : ℕ}

open SpecialUnitaryDeformation GaugeModuli

namespace SpecialUnitaryHandle

variable {ζ : ℂ}

/-- A handle cocycle is an incoming surface cocycle together with a free core variation. -/
abbrev HandleCocycles (x : relationSet r ζ g) :=
  cocycles x × specialUnitaryLieAlgebra (Fin r)

/-- Restriction of a handle cocycle to the outgoing surface appends `(v, 0)`. -/
noncomputable def outgoingCocycles (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleCocycles x →ₗ[ℝ] cocycles (handleExtend r ζ g (x, C)) where
  toFun w := ⟨Fin.snoc w.1.val (w.2, 0), by
    rw [LinearMap.mem_ker, coe_handleExtend_apply,
      commutatorProductLinearizationSpecialUnitary_snoc_one]
    exact w.1.property⟩
  map_add' w z := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' a w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

@[simp]
theorem coe_outgoingCocycles (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    (outgoingCocycles x C w).val = Fin.snoc w.1.val (w.2, 0) := (rfl)

/-- Restriction to the outgoing surface loses no handle cocycle coordinates. -/
theorem outgoingCocycles_injective (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (outgoingCocycles x C) := by
  intro w z h
  have h' := congrArg Subtype.val h
  simp only [coe_outgoingCocycles] at h'
  obtain ⟨h₁, h₂⟩ := Fin.snoc_injective2 h'
  exact Prod.ext (Subtype.ext h₁) (congrArg Prod.fst h₂)

/-- A cocycle at the outgoing surface extends over the handle exactly when its variation of the
last, contractible holonomy vanishes. -/
theorem range_outgoingCocycles (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    Set.range (outgoingCocycles x C) =
      {w | (w.val (Fin.last g)).2 = 0} := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro hw
    have hlast : w.val (Fin.last g) = ((w.val (Fin.last g)).1, 0) := Prod.ext rfl hw
    have hs : Fin.snoc (Fin.init w.val) ((w.val (Fin.last g)).1, 0) = w.val := by
      rw [← hlast, Fin.snoc_init_self]
    have hi : Fin.init w.val ∈
        LinearMap.ker (commutatorProductLinearizationSpecialUnitary x.val) := by
      rw [LinearMap.mem_ker,
        ← commutatorProductLinearizationSpecialUnitary_snoc_one x.val C (Fin.init w.val)
          (w.val (Fin.last g)).1, hs]
      have hw' := w.property
      rw [LinearMap.mem_ker, coe_handleExtend_apply] at hw'
      exact hw'
    exact ⟨(⟨Fin.init w.val, hi⟩, (w.val (Fin.last g)).1), Subtype.ext hs⟩

/-- Infinitesimal conjugation on the handle: conjugate the incoming tuple and the core holonomy. -/
noncomputable def handleCoboundary (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ] HandleCocycles x :=
  (surfaceCoboundary x).prod
    ((LinearMap.fst ℝ _ _).comp ((LinearMap.proj (0 : Fin 1)).comp
      (commutatorProductCoboundary (fun _ : Fin 1 ↦ (C, 1)))))

@[simp]
theorem handleCoboundary_fst (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (handleCoboundary x C Y).1 = surfaceCoboundary x Y := (rfl)

/-- The core coordinate is the coboundary at the new holonomy. -/
@[simp]
theorem handleCoboundary_snd (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (Y : specialUnitaryLieAlgebra (Fin r)) :
    (handleCoboundary x C Y).2 =
      (commutatorProductCoboundary (fun _ : Fin 1 ↦ (C, 1)) Y 0).1 := (rfl)

/-- Restriction commutes with infinitesimal conjugation. -/
@[simp]
theorem outgoingCocycles_handleCoboundary (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) (Y : specialUnitaryLieAlgebra (Fin r)) :
    outgoingCocycles x C (handleCoboundary x C Y) =
      surfaceCoboundary (handleExtend r ζ g (x, C)) Y := by
  apply Subtype.ext
  simpa only [coe_outgoingCocycles, handleCoboundary_fst, coe_surfaceCoboundary,
    coe_handleExtend_apply, handleCoboundary_snd] using
      (commutatorProductCoboundary_snoc_one x.val C Y).symm

/-- First deformation cohomology of the one-handle holonomy model. -/
abbrev HandleH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :=
  HandleCocycles x ⧸ LinearMap.range (handleCoboundary x C)

/-- Restriction from the handle to its outgoing surface on first deformation cohomology. -/
noncomputable def outgoingH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleH1 x C →ₗ[ℝ] SurfaceH1 (handleExtend r ζ g (x, C)) :=
  (LinearMap.range (handleCoboundary x C)).mapQ _ (outgoingCocycles x C) (by
    rintro _ ⟨Y, rfl⟩
    exact ⟨Y, (outgoingCocycles_handleCoboundary x C Y).symm⟩)

@[simp]
theorem outgoingH1_mk (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    outgoingH1 x C (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (outgoingCocycles x C w) := (rfl)

/-- Restriction to the outgoing surface is injective on first deformation cohomology, including
at reducible tuples: an outgoing coboundary comes from the same infinitesimal conjugation on the
handle. -/
theorem outgoingH1_injective (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    Function.Injective (outgoingH1 x C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ w =>
    rw [LinearMap.mem_ker, outgoingH1_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨Y, hY⟩ := hq
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨Y, outgoingCocycles_injective x C
      ((outgoingCocycles_handleCoboundary x C Y).trans hY)⟩

/-- Forgetting the core variation gives restriction to the incoming surface on cohomology. -/
noncomputable def incomingH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    HandleH1 x C →ₗ[ℝ] SurfaceH1 x :=
  (LinearMap.range (handleCoboundary x C)).mapQ _ (LinearMap.fst ℝ _ _) (by
    rintro _ ⟨Y, rfl⟩
    exact ⟨Y, rfl⟩)

@[simp]
theorem incomingH1_mk (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (w : HandleCocycles x) :
    incomingH1 x C (Submodule.Quotient.mk w) = Submodule.Quotient.mk w.1 := (rfl)

/-- Every incoming infinitesimal deformation extends across the handle. -/
theorem incomingH1_surjective (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    Function.Surjective (incomingH1 x C) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ w => exact ⟨Submodule.Quotient.mk (w, 0), incomingH1_mk x C (w, 0)⟩

/-- Vary the core holonomy while keeping the incoming tuple fixed. -/
noncomputable def verticalH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    specialUnitaryLieAlgebra (Fin r) →ₗ[ℝ] HandleH1 x C :=
  (LinearMap.range (handleCoboundary x C)).mkQ.comp (LinearMap.inr ℝ _ _)

@[simp]
theorem verticalH1_apply (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ)
    (v : specialUnitaryLieAlgebra (Fin r)) :
    verticalH1 x C v = Submodule.Quotient.mk (0, v) := (rfl)

/-- The deformations vanishing at the incoming end are precisely the core variations, even for
reducible incoming tuples. -/
theorem range_verticalH1 (x : relationSet r ζ g) (C : specialUnitaryGroup (Fin r) ℂ) :
    LinearMap.range (verticalH1 x C) = LinearMap.ker (incomingH1 x C) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    simp [LinearMap.mem_ker]
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      rw [LinearMap.mem_ker, incomingH1_mk, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨Y, hY⟩ := hq
      refine ⟨w.2 - (handleCoboundary x C Y).2, ?_⟩
      have hw : (0, w.2 - (handleCoboundary x C Y).2) = w - handleCoboundary x C Y := by
        apply Prod.ext <;> simp [← hY]
      rw [verticalH1_apply, hw, Submodule.Quotient.mk_sub]
      simp [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ Y)]

/-- At a primitive twist infinitesimal conjugation on the handle is injective. -/
theorem handleCoboundary_injective (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (handleCoboundary x C) := by
  intro Y Z h
  exact surfaceCoboundary_injective hζ x (congrArg Prod.fst h)

/-- For a primitive twist the vertical infinitesimal deformations form a copy of `𝔰𝔲(r)`.
Together with `range_verticalH1` and `incomingH1_surjective`, this gives the short exact sequence
from the core variations to handle cohomology to incoming surface cohomology. -/
theorem verticalH1_injective (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) : Function.Injective (verticalH1 x C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, verticalH1_apply, Submodule.Quotient.mk_eq_zero] at hv
  obtain ⟨Y, hY⟩ := hv
  have hY0 : Y = 0 := (surfaceCoboundary_injective hζ x).eq_iff.mp (by
    simpa using congrArg Prod.fst hY)
  simpa [hY0] using (congrArg Prod.snd hY).symm

/-- For a primitive twist the handle deformation cohomology has dimension
`(2g - 1)(r² - 1)`. This statement also covers rank one and every nonempty genus-zero case. -/
theorem finrank_handleH1 (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    finrank ℝ (HandleH1 x C) = (2 * g - 1) * (r * r - 1) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (handleCoboundary x C))
  rw [LinearMap.finrank_range_of_inj (handleCoboundary_injective hζ x C),
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin, Module.finrank_prod,
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hq
  have hz := finrank_ker_commutatorProductLinearizationSpecialUnitary
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ x.property)
  exact Nat.add_right_cancel (hq.trans (congrArg (fun n ↦ n + (r * r - 1)) hz))

/-- The handle deformation space has half the combined dimension of the deformation spaces at
its two ends, for every primitive twist. -/
theorem two_mul_finrank_handleH1 (hζ : IsPrimitiveRoot ζ r) (x : relationSet r ζ g)
    (C : specialUnitaryGroup (Fin r) ℂ) :
    2 * finrank ℝ (HandleH1 x C) =
      finrank ℝ (SurfaceH1 x) + finrank ℝ (SurfaceH1 (handleExtend r ζ g (x, C))) := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (surfaceCoboundary x))
  rw [LinearMap.finrank_range_of_inj (surfaceCoboundary_injective hζ x),
    finrank_specialUnitaryLieAlgebra, Fintype.card_fin] at hq
  have hz := finrank_ker_commutatorProductLinearizationSpecialUnitary
    (eq_zero_of_commute_relationSet_of_trace_eq_zero hζ x.property)
  rw [finrank_surfaceH1 hζ, finrank_surfaceH1 hζ, finrank_handleH1 hζ]
  by_cases hg : g = 0
  · subst g
    simp only [Nat.zero_mul, zero_add, Nat.zero_sub, mul_zero, Nat.reduceMul, Nat.sub_self] at *
  · have hmul : (2 * (g + 1) - 2) * (r * r - 1) =
        (2 * g - 2) * (r * r - 1) + 2 * (r * r - 1) := by
      rw [show 2 * (g + 1) - 2 = (2 * g - 2) + 2 by omega, Nat.add_mul]
    have hmul' : (2 * g - 1) * (r * r - 1) =
        (2 * g - 2) * (r * r - 1) + (r * r - 1) := by
      rw [show 2 * g - 1 = (2 * g - 2) + 1 by omega, Nat.add_mul, one_mul]
    rw [hmul, hmul']
    omega

end SpecialUnitaryHandle

end TauCeti
