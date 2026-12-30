/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import TauCeti.Analysis.VonNeumannAlgebra.Cyclic
public import TauCeti.Analysis.VonNeumannAlgebra.SelfAdjointOrbit

/-!
# The self-adjoint orbit of a cyclic separating vector

For a complex star subalgebra and a vector `Ω`, let `K` be the closed real orbit of `Ω`
under the self-adjoint elements. The closed self-adjoint orbit of the centralizer lies
in the symplectic complement of `K`. Density of the full orbit gives `K ⊔ K.mulI = ⊤`.

For a von Neumann algebra, separation gives `K ⊓ K.mulI = ⊥` by applying
`VonNeumannAlgebra.isSeparating_iff_isCyclic_commutant` and taking orthogonal complements.
`VonNeumannAlgebra.standardSubspace` makes the closed orbit of a cyclic separating
vector available to the modular theory of standard real subspaces.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Proposition 4.1.
-/

open ClosedSubmodule
open scoped ComplexStarModule

namespace StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}

local notation "Op" => H →L[ℂ] H

/-- Symplectic orthogonality to the closed orbit can be tested on self-adjoint elements. -/
public theorem mem_symplComp_selfAdjointOrbitClosure_iff {x : H} :
    x ∈ (M.selfAdjointOrbitClosure Ω).symplComp ↔
      ∀ a ∈ M, IsSelfAdjoint a → (inner ℂ (a Ω) x).im = 0 := by
  rw [← mulI_orthogonal_eq_symplComp, mem_mapEquiv_iff,
    mem_orthogonal_selfAdjointOrbitClosure_iff]
  simp [inner_real_eq_re_inner, inner_smul_right, Units.smul_def]

/-- The closed self-adjoint orbit of the centralizer is symplectically orthogonal to the
closed self-adjoint orbit of the algebra, for every vector. -/
public theorem selfAdjointOrbitClosure_centralizer_le_symplComp (M : StarSubalgebra ℂ Op) (Ω : H) :
    (centralizer ℂ (M : Set Op)).selfAdjointOrbitClosure Ω ≤
      (M.selfAdjointOrbitClosure Ω).symplComp := by
  rw [selfAdjointOrbitClosure_le_iff]
  intro b hb sb
  rw [mem_symplComp_selfAdjointOrbitClosure_iff]
  intro a ha sa
  have hs := (sa.commute_iff sb).mp (((mem_centralizer_iff ℂ).mp hb a ha).1)
  rw [← a.adjoint_inner_right, sa.adjoint_eq, ← mul_apply_eq_comp]
  exact hs.isSymmetric.im_inner_self_apply Ω

/-- The vector itself belongs to the symplectic complement of the closed real orbit. -/
@[simp high] public theorem mem_symplComp_selfAdjointOrbitClosure_self
    (M : StarSubalgebra ℂ Op) (Ω : H) : Ω ∈ (M.selfAdjointOrbitClosure Ω).symplComp :=
  M.selfAdjointOrbitClosure_centralizer_le_symplComp Ω (mem_selfAdjointOrbitClosure_self _ _)

/-- A closed real subspace containing the self-adjoint orbit of a cyclic vector is cyclic. -/
public theorem sup_mulI_eq_top_of_selfAdjointOrbitClosure_le
    (hc : Dense ((· Ω) '' (M : Set Op))) {K : ClosedSubmodule ℝ H}
    (hK : M.selfAdjointOrbitClosure Ω ≤ K) : K ⊔ K.mulI = ⊤ := by
  refine _root_.eq_top_iff.mpr fun x _ => closure_minimal ?_ (K ⊔ K.mulI).isClosed (hc x)
  rintro _ ⟨a, ha, rfl⟩
  let b : M := ⟨a, ha⟩
  have mem (c : selfAdjoint M) : M.subtype (c : M) Ω ∈ K :=
    hK (mem_selfAdjointOrbitClosure (Subtype.property _) (c.property.map M.subtype))
  have hI : Complex.I • M.subtype (ℑ b : M) Ω ∈ K.mulI := by
    simpa only [scalarSMulCLE_apply, Units.smul_def, Complex.val_UnitI] using
      (mem_mapEquiv_iff' (scalarSMulCLE H Complex.UnitI) K _).mpr (mem (ℑ b))
  have he := congrArg (ContinuousLinearMap.apply ℂ H Ω)
    (congrArg M.subtype (realPart_add_I_smul_imaginaryPart b))
  simp only [map_add, map_smul, ContinuousLinearMap.apply_apply] at he
  rw [SetLike.mem_coe]
  have h := (K ⊔ K.mulI).add_mem ((le_sup_left : K ≤ K ⊔ K.mulI) (mem (ℜ b)))
    ((le_sup_right : K.mulI ≤ K ⊔ K.mulI) hI)
  rw [he] at h
  exact h

end StarSubalgebra

namespace VonNeumannAlgebra

open StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ω : H}

/-- If `Ω` separates `M`, the closed self-adjoint orbit meets its image under multiplication
by `i` only at zero. -/
public theorem IsSeparating.selfAdjointOrbitClosure_inf_mulI_eq_bot (hs : M.IsSeparating Ω) :
    M.selfAdjointOrbitClosure Ω ⊓ (M.selfAdjointOrbitClosure Ω).mulI = ⊥ := by
  have hc := (M.isSeparating_iff_isCyclic_commutant Ω).mp hs
  have dual := sup_mulI_eq_top_of_selfAdjointOrbitClosure_le
    (M := M.commutant.toStarSubalgebra) hc.dense_image
    (M.selfAdjointOrbitClosure_centralizer_le_symplComp Ω)
  simpa [symplComp, ← ClosedSubmodule.inf_orthogonal, inf_comm] using
    congrArg ClosedSubmodule.orthogonal dual

/-- The standard real subspace associated to a cyclic separating vector. -/
public noncomputable def standardSubspace (hc : M.IsCyclic Ω) (hs : M.IsSeparating Ω) :
    StandardSubspace H where
  toClosedSubmodule := M.selfAdjointOrbitClosure Ω
  IsSeparating := hs.selfAdjointOrbitClosure_inf_mulI_eq_bot
  IsCyclic := sup_mulI_eq_top_of_selfAdjointOrbitClosure_le hc.dense_image le_rfl

/-- The underlying closed real subspace of the standard subspace is the closed orbit. -/
@[simp] public theorem toClosedSubmodule_standardSubspace (hc : M.IsCyclic Ω)
    (hs : M.IsSeparating Ω) :
    (standardSubspace hc hs).toClosedSubmodule = M.selfAdjointOrbitClosure Ω := by
  rfl

end VonNeumannAlgebra
