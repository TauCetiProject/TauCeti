/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Decomposition
public import TauCeti.RepresentationTheory.Irreducible

/-!
# Integral central characters of rational irreducible representations

Scalar matrices act on a rational irreducible representation of `GL n ℂ` by a unique
integer power of the scalar. Every occurring torus weight has the same coordinate sum,
and this sum is the exponent of that central character. Thus the torus weights retain
the central information that is lost on restricting to `SL n`.

The scalar-action formula for an occurring weight holds over any field, without a
finite-dimensionality or rationality assumption. An infinite field is needed to recover
the exponent uniquely from its values on units. Rationality supplies an occurring integer
weight in the complex case; more generally, over an infinite field, it is enough that the weight
spaces span the representation. Rank zero is included: its central exponent is zero.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

namespace TauCeti

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}
  {ρ : Representation K (GL (Fin n) K) W}

/-- A scalar matrix acts on an irreducible representation by the scalar raised to the
coordinate sum of any occurring torus weight. -/
theorem apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot [ρ.IsIrreducible]
    {l : Fin n → ℤ} (hl : weightSpace ρ l ≠ ⊥) (z : Kˣ) (v : W) :
    ρ (GeneralLinearGroup.scalar (Fin n) z) v = ((z ^ (∑ i, l i) : Kˣ) : K) • v := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hl
  let a : K := ((z ^ (∑ i, l i) : Kˣ) : K)
  let f : Module.End K W := ρ (GeneralLinearGroup.scalar (Fin n) z) - a • LinearMap.id
  have hf : ∀ g x, f (ρ g x) = ρ g (f x) := by
    intro g x
    have hc := congrArg (fun g' ↦ ρ g' x) (GeneralLinearGroup.scalar_commute z g)
    simpa [f, map_mul, mul_apply_eq_comp] using hc
  let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf
  have hwf : F w = 0 := by
    have he := apply_scalar_of_mem_weightSpace hw z
    simpa [F, f, a] using sub_eq_zero.mpr he
  have hF : F = 0 := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_left fun hinj ↦
    hw0 (hinj (hwf.trans (map_zero F).symm))
  have hv := DFunLike.congr_fun hF v
  simpa [F, f, a, sub_eq_zero] using hv

/-- An occurring weight determines the exponent of a scalar action over an infinite field.
Irreducibility is not needed when the scalar action is already known. -/
theorem sum_eq_of_forall_apply_scalar_eq_zpow_smul [Infinite K]
    {l : Fin n → ℤ} (hl : weightSpace ρ l ≠ ⊥) {d : ℤ}
    (hd : ∀ (z : Kˣ) (v : W),
      ρ (GeneralLinearGroup.scalar (Fin n) z) v = ((z ^ d : Kˣ) : K) • v) :
    ∑ i, l i = d := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hl
  have he : ∀ z : Kˣ, z ^ (∑ i, l i) = z ^ d := by
    intro z
    apply Units.ext
    apply smul_left_injective K hw0
    exact (apply_scalar_of_mem_weightSpace hw z).symm.trans (hd z w)
  have hchar : weightChar K (fun _ : Fin 1 ↦ ∑ i, l i) =
      weightChar K (fun _ : Fin 1 ↦ d) := by
    apply MonoidHom.ext
    intro t
    simpa [weightChar_apply, torusCharacter_def] using he (t 0)
  exact congrFun (weightChar_injective hchar) 0

/-- Over an infinite field, every occurring weight of an irreducible representation has
the same coordinate sum. This sum records its central character. -/
theorem sum_eq_sum_of_weightSpace_ne_bot [Infinite K] [ρ.IsIrreducible]
    {l m : Fin n → ℤ} (hl : weightSpace ρ l ≠ ⊥) (hm : weightSpace ρ m ≠ ⊥) :
    ∑ i, l i = ∑ i, m i :=
  sum_eq_of_forall_apply_scalar_eq_zpow_smul hl
    (apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot hm)

/-- Over an infinite field, scalar matrices act on an irreducible representation spanned by its
weight spaces by a unique integer power of the scalar. -/
theorem existsUnique_forall_apply_scalar_eq_zpow_smul_of_iSup_eq_top [Infinite K]
    [hρ : ρ.IsIrreducible] (h : ⨆ l : Fin n → ℤ, weightSpace ρ l = ⊤) :
    ∃! d : ℤ, ∀ (z : Kˣ) (v : W),
      ρ (GeneralLinearGroup.scalar (Fin n) z) v = ((z ^ d : Kˣ) : K) • v := by
  have := hρ.nontrivial
  obtain ⟨l, hl⟩ : ∃ l : Fin n → ℤ, weightSpace ρ l ≠ ⊥ := by
    by_contra! hbot
    simp only [hbot, iSup_bot] at h
    exact bot_ne_top h
  exact ⟨∑ i, l i, apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot hl,
    fun d hd ↦ (sum_eq_of_forall_apply_scalar_eq_zpow_smul hl hd).symm⟩

/-- Scalar matrices act on a rational irreducible representation of `GL n ℂ` by a unique
integer power. The exponent is identified with the coordinate sum of every occurring torus
weight by `sum_eq_of_forall_apply_scalar_eq_zpow_smul`. -/
theorem IsRationalRep.existsUnique_forall_apply_scalar_eq_zpow_smul
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin n) ℂ) W} [ρ.IsIrreducible] (h : IsRationalRep ρ) :
    ∃! d : ℤ, ∀ (z : ℂˣ) (v : W),
      ρ (GeneralLinearGroup.scalar (Fin n) z) v = ((z ^ d : ℂˣ) : ℂ) • v :=
  existsUnique_forall_apply_scalar_eq_zpow_smul_of_iSup_eq_top h.iSup_weightSpace_eq_top

end TauCeti
