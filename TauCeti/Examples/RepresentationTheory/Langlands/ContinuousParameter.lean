/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.TameUnipotent
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Padic
public import TauCeti.RepresentationTheory.Langlands.ContinuousParameter.Weil
import Mathlib.Analysis.Complex.Basic
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups

/-!
# Checks for Weil parameters over a topological ring

* Let the Galois group act on an affine group `G` of finite type over `ℂ` with open kernel. Then the
  `G(ℂ)`-coordinate of a Weil parameter over `ℂ` takes finitely many values on inertia.
* Over `ℚ_ℓ`, with `ℓ` different from the residue characteristic, the unipotent tame homomorphism
  `σ ↦ [[1, c t_ℓ(σ)], [0, 1]]` with `c ≠ 0`, extended by `Frob ↦ diag(q, 1)`, is a Weil parameter
  for `GL₂` whose `GL₂(ℚ_ℓ)`-coordinate takes infinitely many values on inertia. It is an
  L-parameter in the sense of Fargues and Scholze.
-/

public section

noncomputable section

open CategoryTheory TauCeti.ClassFieldTheory TauCeti.GeneralLinear TauCeti.Langlands WithConv
open _root_.ValuativeRel

namespace TauCeti.Examples

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Let `G` be an affine group of finite type over `ℂ`, with any Galois action with open kernel. The
`G(ℂ)`-coordinate of a Weil parameter over `ℂ` takes finitely many values on inertia. -/
example {H : CommHopfAlgCat ℂ} [Algebra.FiniteType ℂ H]
    {ρ : Field.absoluteGaloisGroup F →* Aut H}
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup F))) (φ : WeilParameter ρ ℂ) :
    (Set.range fun τ : inertiaSubgroup F ↦ (φ (inertiaToWeil F τ)).left).Finite :=
  φ.finite_range_inertia
    (Subgroup.isOpen_mono (H₁ := ρ.ker.comap ((weilToAbsolute F).comp (inertiaToWeil F)))
      (fun _ hτ ↦ CommHopfAlgCat.ker_le_ker_pointsAction (ρ.comp (weilToAbsolute F)) ℂ hτ)
      (hρ.preimage ((continuous_weilToAbsolute F).comp
        (isOpenEmbedding_inertiaToWeil F).continuous)))
    PointTopology.hasNoSmallSubgroups

variable {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar 𝓀[F]))
  (e : PadicTateTwist ℓ (AlgebraicClosure F) ≃ₜ+ ℤ_[ℓ]) (c : ℚ_[ℓ])
  {f : WeilGroup F} (hf : IsArithFrobeniusLift F (weilToAbsolute F f))

/-- The unipotent tame homomorphism `W_F → GL₂(ℚ_ℓ)` as a Weil parameter over `ℚ_ℓ` for `GL₂` with
the trivial Galois action. -/
def tameUnipotentWeilParameter :
    WeilParameter (F := F) (1 : _ →* Aut (coordinateHopfAlgebra ℤ_[ℓ] 2)) ℚ_[ℓ] :=
  (ContinuousParameter.equivContinuousMonoidHom
    (by rw [MonoidHom.one_comp, CommHopfAlgCat.pointsAction_one])).symm
    ((pointsContinuousMulEquiv 2).symm.toContinuousMonoidHom.comp
      (tameUnipotentParameter hℓ e c hf))

theorem tameUnipotentWeilParameter_left (w : WeilGroup F) :
    (tameUnipotentWeilParameter hℓ e c hf w).left =
      (pointsMulEquiv 2).symm (tameUnipotentParameter hℓ e c hf w) := by
  simp [tameUnipotentWeilParameter]

variable {c}

/-- For `c ≠ 0` the `GL₂(ℚ_ℓ)`-coordinate of the unipotent tame Weil parameter takes infinitely many
values on inertia. -/
theorem infinite_range_tameUnipotentWeilParameter_inertia (hc : c ≠ 0) :
    (Set.range fun τ : inertiaSubgroup F ↦
      (tameUnipotentWeilParameter hℓ e c hf (inertiaToWeil F τ)).left).Infinite := by
  simp only [tameUnipotentWeilParameter_left]
  rw [Set.range_comp' (pointsMulEquiv 2).symm]
  exact (infinite_range_tameUnipotentParameter_comp_inertiaToWeil hℓ e hf hc).image
    (pointsMulEquiv 2).symm.injective.injOn

/-- The unipotent tame Weil parameter comes from an L-parameter in the sense of Fargues and Scholze,
which is defined without the topology of `ℚ_ℓ`. -/
example : ∃ φ : LParameter (1 : _ →* Aut (coordinateHopfAlgebra ℤ_[ℓ] 2))
      (⟨weilToAbsolute F, continuous_weilToAbsolute F⟩ : WeilGroup F →ₜ* _) ℚ_[ℓ],
    ∀ w, φ w = (pointsMulEquiv 2).symm (tameUnipotentParameter hℓ e c hf w) :=
  -- The coercion of `⟨weilToAbsolute F, _⟩` to a homomorphism of groups is `weilToAbsolute F` by
  -- definition, but not syntactically, so the lemmas are used as terms.
  ⟨LParameter.continuousParameterEquiv.symm (tameUnipotentWeilParameter hℓ e c hf), fun w ↦
    (LParameter.continuousParameterEquiv_symm_apply _ w).trans
      (tameUnipotentWeilParameter_left hℓ e c hf w)⟩

end TauCeti.Examples
