/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension

/-!
# Local homogeneity of Clifford units is a closed condition

A Clifford element `x` over a commutative ring `R` is locally homogeneous
(`CliffordAlgebra.IsLocallyHomogeneous`) when some idempotent `e` of `R` makes `e x` even and
`(1 - e) x` odd. For a *unit* `x` of the Clifford algebra of a form on a projective module this is
the vanishing of the products of the coordinates of the even part `x₀` with those of the odd part
`x₁`, that is, `f(x₀) • x₁ = 0` for every linear functional `f`
(`CliffordAlgebra.isLocallyHomogeneous_units_iff`). In this form the condition is given by
equations, with no quantifier over idempotents, so it cuts out a closed subscheme of the unit group
scheme of the Clifford algebra.

If `x y = 1`, the even part of this identity is `x₀ y₀ + x₁ y₁ = 1`. For a linear retraction `φ` of
the scalars, `e = φ(x₀ y₀)` and `1 - e = φ(x₁ y₁)`; the first is a linear combination of
coordinates of `x₀` and the second of coordinates of `x₁`, so `e x₁ = 0` and `(1 - e) x₀ = 0`.
-/

public section

namespace CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- A Clifford element is the sum of its even and odd parts. -/
theorem proj_evenOdd_zero_add_proj_evenOdd_one (x : CliffordAlgebra Q) :
    GradedAlgebra.proj (evenOdd Q) 0 x + GradedAlgebra.proj (evenOdd Q) 1 x = x := by
  classical
  have h := DirectSum.sum_support_decompose (evenOdd Q) x
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ by
    simpa [DFinsupp.mem_support_iff] using hi)] at h
  -- `ZMod 2` is `Fin 2`, so the sum over it has the two terms `0` and `1`.
  exact (Fin.sum_univ_two (fun i : Fin 2 ↦ GradedAlgebra.proj (evenOdd Q) i x)).symm.trans h

/-- The parity-`i` part of a Clifford element has parity `i`. -/
theorem proj_evenOdd_mem (i : ZMod 2) (x : CliffordAlgebra Q) :
    GradedAlgebra.proj (evenOdd Q) i x ∈ evenOdd Q i := by
  rw [GradedAlgebra.proj_apply]
  exact SetLike.coe_mem _

/-- A Clifford element is even exactly when its odd part vanishes. -/
theorem mem_even_iff_proj_evenOdd_one_eq_zero {x : CliffordAlgebra Q} :
    x ∈ even Q ↔ GradedAlgebra.proj (evenOdd Q) 1 x = 0 := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  constructor
  · intro hx
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ hx (by decide)]
  · intro hx
    rw [← proj_evenOdd_zero_add_proj_evenOdd_one x, hx, add_zero]
    exact proj_evenOdd_mem 0 x

/-- The parity-`i` part of an element of parity `i` is the element itself. -/
theorem proj_evenOdd_of_mem {i : ZMod 2} {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q i) :
    GradedAlgebra.proj (evenOdd Q) i x = x := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hx]

/-- The parity-`j` part of an element of parity `i ≠ j` vanishes. -/
theorem proj_evenOdd_of_mem_ne {i j : ZMod 2} (hij : i ≠ j) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q i) : GradedAlgebra.proj (evenOdd Q) j x = 0 := by
  rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ hx hij]

/-- The even part of the identity `x y = 1` is `x₀ y₀ + x₁ y₁ = 1`. -/
private theorem proj_mul_proj_add_of_mul_eq_one {x y : CliffordAlgebra Q} (hxy : x * y = 1) :
    GradedAlgebra.proj (evenOdd Q) 0 x * GradedAlgebra.proj (evenOdd Q) 0 y +
      GradedAlgebra.proj (evenOdd Q) 1 x * GradedAlgebra.proj (evenOdd Q) 1 y = 1 := by
  set p := GradedAlgebra.proj (evenOdd Q)
  have hmem (i : ZMod 2) (z : CliffordAlgebra Q) : p i z ∈ evenOdd Q i := proj_evenOdd_mem i z
  have h00 : ((0 : ZMod 2) + 0) = 0 := rfl
  have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
  have h01 : ((0 : ZMod 2) + 1) = 1 := rfl
  have h10 : ((1 : ZMod 2) + 0) = 1 := rfl
  have hsum : (p 0 x * p 0 y + p 1 x * p 1 y) + (p 0 x * p 1 y + p 1 x * p 0 y) = 1 := by
    rw [← hxy]
    conv_rhs => rw [← proj_evenOdd_zero_add_proj_evenOdd_one x,
      ← proj_evenOdd_zero_add_proj_evenOdd_one y]
    noncomm_ring
  have hev : p 0 x * p 0 y + p 1 x * p 1 y ∈ evenOdd Q 0 :=
    add_mem (h00 ▸ SetLike.GradedMul.mul_mem (hmem 0 _) (hmem 0 _))
      (h11 ▸ SetLike.GradedMul.mul_mem (hmem 1 _) (hmem 1 _))
  have hodd : p 0 x * p 1 y + p 1 x * p 0 y ∈ evenOdd Q 1 :=
    add_mem (h01 ▸ SetLike.GradedMul.mul_mem (hmem 0 _) (hmem 1 _))
      (h10 ▸ SetLike.GradedMul.mul_mem (hmem 1 _) (hmem 0 _))
  have h := congrArg (p 0) hsum
  rwa [map_add, proj_evenOdd_of_mem hev, proj_evenOdd_of_mem_ne (by decide) hodd, add_zero,
    proj_evenOdd_of_mem (SetLike.one_mem_graded (evenOdd Q))] at h

/-- The Clifford algebra of a form on a projective module is a retract of the Clifford algebra of a
form on a free module. -/
private theorem exists_map_comp_map_eq_id [Module.Projective R M] (Q : QuadraticForm R M) :
    ∃ (Q' : QuadraticForm R (M →₀ R)) (i : Q →qᵢ Q') (s : Q' →qᵢ Q),
      (map s).comp (map i) = AlgHom.id R (CliffordAlgebra Q) := by
  obtain ⟨g, hg⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  refine ⟨Q.comp (Finsupp.linearCombination R id),
    ⟨g, fun m ↦ congrArg Q (LinearMap.congr_fun hg m)⟩, ⟨_, fun _ ↦ rfl⟩, ?_⟩
  rw [map_comp_map, ← map_id]
  exact congrArg map (QuadraticMap.Isometry.ext fun m ↦ LinearMap.congr_fun hg m)

/-- The Clifford algebra of a form on a projective module is projective. -/
theorem projective_of_projective [Module.Projective R M] (Q : QuadraticForm R M) :
    Module.Projective R (CliffordAlgebra Q) := by
  obtain ⟨Q', i, s, h⟩ := exists_map_comp_map_eq_id Q
  exact .of_split (map i).toLinearMap (map s).toLinearMap (congrArg AlgHom.toLinearMap h)

/-- The scalars are a direct summand of the Clifford algebra of a form on a projective module. -/
theorem exists_leftInverse_algebraMap_of_projective [Module.Projective R M]
    (Q : QuadraticForm R M) :
    ∃ φ : CliffordAlgebra Q →ₗ[R] R, ∀ r, φ (algebraMap R (CliffordAlgebra Q) r) = r := by
  obtain ⟨Q', i, -, -⟩ := exists_map_comp_map_eq_id Q
  obtain ⟨φ, hφ⟩ := exists_leftInverse_algebraMap_of_free Q'
  exact ⟨φ ∘ₗ (map i).toLinearMap, fun r ↦ by simpa using hφ r⟩

/-- **Local homogeneity of a Clifford unit is a closed condition.** A unit `x` of the Clifford
algebra of a form on a projective module is locally homogeneous exactly when every coordinate of
its even part annihilates its odd part. -/
theorem isLocallyHomogeneous_units_iff [Module.Projective R M] (x : (CliffordAlgebra Q)ˣ) :
    IsLocallyHomogeneous (x : CliffordAlgebra Q) ↔
      ∀ f : Module.Dual R (CliffordAlgebra Q),
        f (GradedAlgebra.proj (evenOdd Q) 0 x) • GradedAlgebra.proj (evenOdd Q) 1
          (x : CliffordAlgebra Q) = 0 := by
  set p := GradedAlgebra.proj (evenOdd Q)
  have hmem (i : ZMod 2) (z : CliffordAlgebra Q) : p i z ∈ evenOdd Q i := proj_evenOdd_mem i z
  have hsum (z : CliffordAlgebra Q) : p 0 z + p 1 z = z := proj_evenOdd_zero_add_proj_evenOdd_one z
  have := projective_of_projective Q
  rw [isLocallyHomogeneous_iff]
  constructor
  · rintro ⟨e, -, h0, h1⟩ f
    have h1' : e • p 1 x = 0 := by rw [← map_smul, proj_evenOdd_of_mem_ne (by decide) h0]
    have h0' : (1 - e) • p 0 x = 0 := by rw [← map_smul, proj_evenOdd_of_mem_ne (by decide) h1]
    have hx : p 0 x = e • p 0 x := by rwa [sub_smul, one_smul, sub_eq_zero] at h0'
    rw [hx, map_smul, smul_eq_mul, mul_comm, mul_smul, h1', smul_zero]
  · intro h
    -- the condition is symmetric in the two parts, as the Clifford algebra is projective
    have h' (f : Module.Dual R (CliffordAlgebra Q)) : f (p 1 x) • p 0 x = 0 := by
      refine (Module.forall_dual_apply_eq_zero_iff R _).mp fun g ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, h g, map_zero]
    obtain ⟨φ, hφ⟩ := exists_leftInverse_algebraMap_of_projective Q
    have hφ1 : φ 1 = 1 := by simpa using hφ 1
    set y : CliffordAlgebra Q := ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
    have hone : p 0 x * p 0 y + p 1 x * p 1 y = 1 :=
      proj_mul_proj_add_of_mul_eq_one (Units.mul_inv x)
    set e := φ (p 0 x * p 0 y)
    have he' : 1 - e = φ (p 1 x * p 1 y) := by
      rw [← hφ1, ← hone, map_add, add_sub_cancel_left]
    have h1 : e • p 1 x = 0 := h (φ ∘ₗ LinearMap.mulRight R (p 0 y))
    have h0 : (1 - e) • p 0 x = 0 := by
      rw [he']
      exact h' (φ ∘ₗ LinearMap.mulRight R (p 1 y))
    refine ⟨e, ?_, ?_, ?_⟩
    · have : (1 - e) * e = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, h0, zero_mul, map_zero]
      rw [sub_mul, one_mul, sub_eq_zero] at this
      exact this.symm
    · rw [← hsum x, smul_add, h1, add_zero]
      exact Submodule.smul_mem _ _ (hmem 0 _)
    · rw [← hsum x, smul_add, h0, zero_add]
      exact Submodule.smul_mem _ _ (hmem 1 _)

end CliffordAlgebra
