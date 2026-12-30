/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import TauCeti.Algebra.Group.Units.Basic

/-!
# Even Clifford elements in dimension one

Every even element of a rank-one Clifford algebra is the image of a scalar, over any field,
including one of characteristic two; more generally this holds for a cyclic module over any
commutative ring. The corresponding statement for units follows from the
unit-lifting lemma for a homomorphism out of a group with zero.

The scalar calculation follows the standard Clifford algebra argument; see H. B. Lawson and
M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §2.

## Main results

* `CliffordAlgebra.exists_eq_algebraMap_of_mem_even_of_isPrincipal`: every even element is a scalar
  for a cyclic module over a commutative ring.
* `CliffordAlgebra.exists_eq_algebraMap_of_mem_even_of_finrank_eq_one`: every even element is a
  scalar in dimension one.
* `CliffordAlgebra.exists_eq_unitsMap_algebraMap_of_mem_even_of_finrank_eq_one`: every even unit
  comes from a unit of the base field.
-/

public section

namespace CliffordAlgebra

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V)

/-- **Every even Clifford element of a cyclic module is a scalar**, over any commutative ring. This
covers the free modules of rank zero and one. -/
theorem exists_eq_algebraMap_of_mem_even_of_isPrincipal {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [hM : Module.IsPrincipal R M] (Q : QuadraticForm R M)
    (y : CliffordAlgebra Q) (hy : y ∈ even Q) :
    ∃ a : R, y = algebraMap R (CliffordAlgebra Q) a := by
  obtain ⟨v, hv⟩ := hM.principal
  have hspan (m : M) : ∃ a : R, a • v = m :=
    Submodule.mem_span_singleton.mp (hv ▸ Submodule.mem_top)
  induction y, hy using even_induction with
  | algebraMap a => exact ⟨a, rfl⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihz
    exact ⟨a + b, by rw [ha, hb, map_add]⟩
  | ι_mul_ι_mul m₁ m₂ y _ ih =>
    obtain ⟨a, rfl⟩ := hspan m₁
    obtain ⟨b, rfl⟩ := hspan m₂
    obtain ⟨c, hc⟩ := ih
    exact ⟨a * b * Q v * c, by
      rw [hc, map_smul, map_smul, smul_mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul,
        ← map_mul]⟩

/-- In dimension one, every even Clifford element equals the image of a scalar, over any field. -/
theorem exists_eq_algebraMap_of_mem_even_of_finrank_eq_one
    (hV : Module.finrank K V = 1) (y : CliffordAlgebra Q) (hy : y ∈ even Q) :
    ∃ a : K, y = algebraMap K (CliffordAlgebra Q) a := by
  have := Module.finite_of_finrank_eq_succ hV
  have := Module.finrank_le_one_iff_top_isPrincipal.mp hV.le
  exact exists_eq_algebraMap_of_mem_even_of_isPrincipal Q y hy

/-- In dimension one, every even Clifford unit equals the image of a unit of the base field. -/
theorem exists_eq_unitsMap_algebraMap_of_mem_even_of_finrank_eq_one
    (hV : Module.finrank K V = 1) (x : (CliffordAlgebra Q)ˣ)
    (hx : (x : CliffordAlgebra Q) ∈ even Q) :
    ∃ a : Kˣ, x = Units.map (algebraMap K (CliffordAlgebra Q)) a := by
  obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_mem_even_of_finrank_eq_one Q hV x hx
  rcases subsingleton_or_nontrivial (CliffordAlgebra Q) with htriv | hnontriv
  · have : Subsingleton (CliffordAlgebra Q) := htriv
    exact ⟨1, Subsingleton.elim _ _⟩
  have : Nontrivial (CliffordAlgebra Q) := hnontriv
  obtain ⟨b, hb⟩ :=
    (TauCeti.mem_range_iff_exists_units_map_eq
      (algebraMap K (CliffordAlgebra Q)) x).mp ⟨a, ha.symm⟩
  exact ⟨b, hb.symm⟩

end CliffordAlgebra
