/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Quotient.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.Hom

/-!
# Quotient identifications from inner-product identities

Let `π : A → D` be a `⋆`-homomorphism with kernel `I`, and let `E` and `G` be Hilbert modules
over `A` and `D`, with `G` and `E/EI` complete. Suppose `ι : V → E` and `Q : V → G` are linear
maps satisfying `⟨Q s, Q t⟩ = π ⟨ι s, ι t⟩`, such that `Q` and the composite `V → E → E/EI` have
dense range. Then `ι s ↦ Q s` induces an isometric isomorphism `E/EI ≅ G`,
`CStarModule.quotientLinearIsometryEquivOfDenseRange`. It is `LinearEquiv.extendOfIsometry`
applied to the identity of `V`, along the dense maps `V → E/EI` and `Q`; the norms agree because
`‖π a‖` is the norm of the class of `a` in `A/I`.
For right Hilbert modules over `C` and `D`, apply this with `π.op` and `I.op`.
-/

public section

open TwoSidedIdeal

namespace CStarModule

variable {A D E G V : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul D G] [CStarModule D G]
  [AddCommGroup V] [Module ℂ V]

omit [StarOrderedRing D] in
/-- If `⟨y, y⟩ = π ⟨x, x⟩` for a `⋆`-homomorphism `π` with kernel `I`, then `y` has the norm of
the class of `x` in `E/EI`. -/
private theorem norm_eq_norm_mk_of_inner_self_eq (I : TwoSidedIdeal A) {π : A →⋆ₙₐ[ℂ] D}
    (hπ : ∀ a, π a = 0 ↔ a ∈ I) {x : E} {y : G} (hxy : inner D y y = π (inner A x x)) :
    ‖y‖ = ‖(Submodule.Quotient.mk x : E ⧸ idealSubmodule I E)‖ := by
  have hI : I = TwoSidedIdeal.ker π :=
    SetLike.ext fun a => (hπ a).symm.trans (TwoSidedIdeal.mem_ker π).symm
  have : IsClosed (I : Set A) := hI.symm ▸ NonUnitalStarAlgHom.isClosed_ker π
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h : ‖π (inner A x x)‖ = ‖TwoSidedIdeal.Quotient.mk I (inner A x x)‖ := by
    rw [π.norm_apply_eq_infDist_ker, TwoSidedIdeal.Quotient.norm_mk_eq_infDist, hI]
  rw [norm_mk_idealSubmodule_sq, ← h, ← hxy]
  exact norm_sq_eq D

variable (π : A →⋆ₙₐ[ℂ] D) {ι : V →ₗ[ℂ] E} {Q : V →ₗ[ℂ] G}
  (h : ∀ s t : V, inner D (Q s) (Q t) = π (inner A (ι s) (ι t)))
  [CompleteSpace G] (I : TwoSidedIdeal A) [CompleteSpace (E ⧸ idealSubmodule I E)]
  (hπ : ∀ a, π a = 0 ↔ a ∈ I) (hι : DenseRange ((idealSubmodule I E).mkQ ∘ₗ ι))
  (hQ : DenseRange Q)

/-- Let `G` and `E/EI` be complete. Suppose `ι : V → E` and `Q : V → G` satisfy
`⟨Q s, Q t⟩ = π ⟨ι s, ι t⟩`, where `π` is a `⋆`-homomorphism with kernel `I`, and `Q` and
`V → E → E/EI` have dense range. Then `ι s ↦ Q s` induces an isometric isomorphism `E/EI ≅ G`. -/
noncomputable def quotientLinearIsometryEquivOfDenseRange :
    (E ⧸ idealSubmodule I E) ≃ₗᵢ[ℂ] G :=
  (LinearEquiv.refl ℂ V).extendOfIsometry ((idealSubmodule I E).mkQ ∘ₗ ι) Q hι hQ
    fun s => norm_eq_norm_mk_of_inner_self_eq I hπ (h s s)

omit [StarOrderedRing D] in
/-- The induced isomorphism sends the class of `ι s` to `Q s`. -/
@[simp] theorem quotientLinearIsometryEquivOfDenseRange_mk (s : V) :
    quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ (Submodule.Quotient.mk (ι s)) = Q s :=
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ V) ((idealSubmodule I E).mkQ ∘ₗ ι) Q _ _ _ s

omit [StarOrderedRing D] in
/-- The inverse takes the dense generator `Q s` to the class of `ι s`. -/
@[simp] theorem quotientLinearIsometryEquivOfDenseRange_symm_apply (s : V) :
    (quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ).symm (Q s) =
      Submodule.Quotient.mk (ι s) :=
  LinearEquiv.extendOfIsometry_symm_eq (LinearEquiv.refl ℂ V) ((idealSubmodule I E).mkQ ∘ₗ ι) Q
    _ _ _ s

/-- `quotientLinearIsometryEquivOfDenseRange` preserves inner products up to `π`. -/
@[simp] theorem inner_quotientLinearIsometryEquivOfDenseRange_mk (z w : E) :
    inner D (quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ (Submodule.Quotient.mk z))
        (quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ (Submodule.Quotient.mk w)) =
      π (inner A z w) := by
  have : IsClosed (I : Set A) := by
    rw [show I = TwoSidedIdeal.ker π from
      SetLike.ext fun a => (hπ a).symm.trans (TwoSidedIdeal.mem_ker π).symm]
    exact NonUnitalStarAlgHom.isClosed_ker π
  let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing _
  set U := quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ
  let ρ := TwoSidedIdeal.Quotient.liftStarAlgHom I π fun a ha => (hπ a).2 ha
  -- Both sides are continuous on `E/EI` and agree on the dense classes of `ι V`.
  have key (x y : E ⧸ idealSubmodule I E) : inner D (U x) (U y) = ρ (inner (A ⧸ I) x y) :=
    hι.induction_on₂ (isClosed_eq ((continuous_inner (A := D) (E := G)).comp
      ((U.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd)))
      ((ρ.toContinuousLinearMap.continuous.congr (congrFun ρ.coe_toContinuousLinearMap)).comp
        (continuous_inner (A := A ⧸ I) (E := E ⧸ idealSubmodule I E))))
      (fun s t => by simp [U, ρ, h]) x y
  rw [key, inner_mk_mk, TwoSidedIdeal.Quotient.liftStarAlgHom_mk]

/-- The isometry of quotients transports the coefficient action along `π`. -/
@[simp]
theorem quotientLinearIsometryEquivOfDenseRange_mk_smul (a : A) (z : E) :
    quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ (Submodule.Quotient.mk (a • z)) =
      π a • quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ (Submodule.Quotient.mk z) := by
  apply ext_inner_left (A := D)
  intro y
  obtain ⟨w, rfl⟩ := (quotientLinearIsometryEquivOfDenseRange π h I hπ hι hQ).surjective y
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [inner_smul_right, inner_quotientLinearIsometryEquivOfDenseRange_mk,
    inner_quotientLinearIsometryEquivOfDenseRange_mk, inner_smul_right, map_mul]

end CStarModule
