/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.IntegralUnits
public import TauCeti.NumberTheory.NumberField.Global.RayClass.TransitionKernel
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Relative

/-!
# Ray classes of local units at a product modulus

Let `p` be a nonzero natural number. Every ray class modulo `pⁿ 𝔣` trivial modulo `𝔣` has
a representative supported above `p`. If `(p)` is prime to `𝔣`, such a tuple has trivial class
exactly when it agrees modulo `pⁿ` with a diagonal base congruence unit, and its residue modulo
`pⁿ` extended by one at `𝔣` gives the inverse idele ray class.

## References

* J. S. Milne, *Class Field Theory*, V, Theorem 1.7, p. 150.
-/

public section

open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.LocalUnitsAt

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [NeZero p] {𝔣 : Modulus K}

/-- If the quotient of a tuple by a diagonal base congruence unit extends to an idele
congruent to one modulo `pⁿ 𝔣`, the tuple has trivial ray class modulo `pⁿ 𝔣`.
This holds even when `(p)` and `𝔣` share factors. -/
theorem rayClassQuotient_toIdele_eq_one_of_mem (u : LocalUnitsAt (𝓞 K) K p) (n : ℕ)
    {ε : (𝓞 K)ˣ} (hε : ε ∈ unitsCongruenceSubgroup 𝔣)
    (hu : toIdele (𝓞 K) K p (u * (diagonal (𝓞 K) K p ε)⁻¹) ∈
      ideleCongruenceSubgroup (Modulus.spanNat K (p ^ n) * 𝔣)) :
    rayClassQuotient (Modulus.spanNat K (p ^ n) * 𝔣) (toIdele (𝓞 K) K p u) = 1 := by
  rw [← MonoidHom.mem_ker, ker_rayClassQuotient, mk_mem_raySubgroup_iff, Subgroup.mem_sup]
  exact ⟨_, (u.toIdele_mul_diagonal_inv_mem_ideleCongruenceSubgroup_iff n hε).mp hu, _,
    MonoidHom.mem_range.mpr ⟨_, rfl⟩, inv_mul_cancel_right _ _⟩

/-- When `(p)` is prime to `𝔣`, the reduction of a tuple modulo `pⁿ` extended by one at `𝔣`
has as ray class the inverse of the class of the idele supported above `p`. -/
theorem _root_.IsCoprime.coprimeResidueRayClass_reduction
    (h : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p) :
    -- The span used by reduction is definitionally the finite part of spanNat K (p ^ n).
    (h.spanNat_pow_finitePart n).coprimeResidueRayClass (reduction (𝓞 K) K p n u) =
      (rayClassQuotient (Modulus.spanNat K (p ^ n) * 𝔣) (toIdele (𝓞 K) K p u))⁻¹ := by
  refine (IsCoprime.coprimeResidueRayClass_apply _ _).trans ?_
  rw [← unitsMap_integralAdelesToQuotient_toIntegralAdelesUnits p h.symm, toIdele_apply,
    residueRayClass_unitsMap_integralAdelesToQuotient]

/-- When `(p)` is prime to `𝔣`, a tuple has trivial ray class modulo `pⁿ 𝔣` exactly when
its reduction modulo `pⁿ` is the residue of a global unit congruent to one modulo `𝔣`. -/
theorem _root_.IsCoprime.rayClassQuotient_toIdele_eq_one_iff
    (h : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) (n : ℕ)
    (u : LocalUnitsAt (𝓞 K) K p) :
    rayClassQuotient (Modulus.spanNat K (p ^ n) * 𝔣) (toIdele (𝓞 K) K p u) = 1 ↔
      reduction (𝓞 K) K p n u ∈ (unitsCongruenceSubgroup 𝔣).map
        (Units.map (Ideal.Quotient.mk (Ideal.span {((p ^ n : ℕ) : 𝓞 K)}))) := by
  have hk := (h.spanNat_pow_finitePart n).ker_coprimeResidueRayClass (by simp)
  rw [← inv_eq_one, ← h.coprimeResidueRayClass_reduction]
  -- The finite part of spanNat K (p ^ n) is definitionally the span used by reduction.
  exact MonoidHom.mem_ker.symm.trans (SetLike.ext_iff.mp hk _)

/-- Every ray class modulo `pⁿ 𝔣` trivial modulo `𝔣` is represented by units above `p`. -/
theorem exists_rayClassQuotient_toIdele_eq (n : ℕ)
    (c : RayClassGroup (Modulus.spanNat K (p ^ n) * 𝔣))
    (hc : classMap (𝔣.dvd_mul_left _) c = 1) :
    ∃ u : LocalUnitsAt (𝓞 K) K p,
      rayClassQuotient (Modulus.spanNat K (p ^ n) * 𝔣) (toIdele (𝓞 K) K p u) = c := by
  obtain ⟨a, rfl⟩ := rayClassQuotient_surjective _ c
  rw [classMap_rayClassQuotient, ← MonoidHom.mem_ker, ker_rayClassQuotient] at hc
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
  let u : LocalUnitsAt (𝓞 K) K p := fun v ↦ (v.val.adicCompletionIntegers K).unitGroupMulEquiv
    (v.val.unitGroupOfMemUnitFiltration
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v.val))
  have hu := u.inv_toIdele_mul_mem_ideleCongruenceSubgroup n hx fun v hv ↦
    Units.ext (by simp [hv, u])
  refine ⟨u, ?_⟩
  rw [eq_comm, MonoidHom.eq_iff, ker_rayClassQuotient]
  exact mem_raySubgroup_iff.mpr ⟨_, hu, by rw [map_mul, map_inv, QuotientGroup.mk'_apply]⟩

end TauCeti.GlobalNumberFields.LocalUnitsAt
