/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Computability.SingleOracle.Evaln

/-!
# Finite use on total oracles

A halting computation relative to a total oracle `O : ℕ → ℕ` reads only finitely many answers, so
its output is still a value relative to every oracle agreeing with `O` on a long enough prefix:
for some `m`, every `O'` in the cylinder `PiNat.cylinder O m` around `O` in Baire space gives the
same value. The value is the output of a successful bounded run against the answers of `O`
(completeness of bounded evaluation). The run reads only answers below its use, so it succeeds with
the same output against the answers of `O'`, and that output is a value relative to `O'`
(soundness).

The length of the prefix depends on the oracle. The program computing `O (O n)` reads `O 0` and
then `O (O 0)` on input `0`; no single prefix length serves every oracle.

## Main results

* `TauCeti.Oracle.Single.Code.exists_cylinder_mem_eval`: a value of a program relative to a total
  oracle is a value relative to every oracle agreeing with it on a long enough prefix.
* `TauCeti.Oracle.Single.Code.isOpen_dom_eval`: the halting locus of a program on a fixed input
  is open in Baire space.
* `TauCeti.Oracle.Single.Code.isClosed_not_dom_eval`: the divergence locus of a program on a
  fixed input is closed in Baire space.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, the use principle
  III.1.9, here for total oracles and the cylinders of Baire space.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- **Finite use.** A value of `e` on input `n` relative to a total oracle `O` is a value relative
to every oracle in a cylinder around `O`. -/
theorem exists_cylinder_mem_eval {O : ℕ → ℕ} {e : Code} {n y : ℕ}
    (h : y ∈ eval (O : ℕ →. ℕ) e n) :
    ∃ m, ∀ O' ∈ PiNat.cylinder O m, y ∈ eval (O' : ℕ →. ℕ) e n := by
  obtain ⟨k, d, hd, rfl⟩ :=
    exists_evaln_eq_some_of_mem_eval (σ := fun z => some (O z))
      (fun z y hy => by rw [PFun.coe_val, Part.mem_some_iff] at hy; simp [hy]) h
  -- the successful run reads only answers below its use
  refine ⟨d.use, fun O' hO' => ?_⟩
  have hd' : evaln (fun z => some (O' z)) k e n = some d :=
    evaln_eq_some_of_eqOn hd fun z hz => by
      simp [(PiNat.mem_cylinder_iff.1 hO' z (Set.mem_Iio.1 hz)).symm]
  exact evaln_sound hd' fun z _ w hw => by
    simp only [Option.some.injEq] at hw
    simp [PFun.coe_val, hw]

/-- The halting locus of a program on a fixed input is open in Baire space. -/
theorem isOpen_dom_eval (e : Code) (n : ℕ) :
    IsOpen {O : ℕ → ℕ | (eval (O : ℕ →. ℕ) e n).Dom} := by
  rw [isOpen_iff_forall_mem_open]
  intro O hO
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hO
  obtain ⟨m, hm⟩ := exists_cylinder_mem_eval hv
  exact ⟨PiNat.cylinder O m, fun O' hO' => Part.dom_iff_mem.2 ⟨v, hm O' hO'⟩,
    PiNat.isOpen_cylinder (fun _ => ℕ) O m, PiNat.self_mem_cylinder O m⟩

/-- The divergence locus of a program on a fixed input is closed in Baire space. -/
theorem isClosed_not_dom_eval (e : Code) (n : ℕ) :
    IsClosed {O : ℕ → ℕ | ¬ (eval (O : ℕ →. ℕ) e n).Dom} := by
  simpa only [← isOpen_compl_iff, Set.compl_ofPred, not_not] using isOpen_dom_eval e n

end TauCeti.Oracle.Single.Code
