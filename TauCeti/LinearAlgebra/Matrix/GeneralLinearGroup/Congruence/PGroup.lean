/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# The kernel of reduction on `GL_n` is a `p`-group

Let `f : R →+* S` be a homomorphism of commutative rings whose kernel consists of nilpotent
elements, and let `p` be nilpotent in `R`; examples are the reductions `ℤ/pᵃ → ℤ/pᵇ` with
`1 ≤ b ≤ a`, and the reduction of an Artinian local ring to its residue field of characteristic
`p`. Then the kernel of `GL_n(R) → GL_n(S)` is a `p`-group
(`Matrix.GeneralLinearGroup.isPGroup_ker_map`). So an element of `GL_n(S)` of order prime to `p` in
the image of a subgroup of `GL_n(R)` lifts to an element of that subgroup of the same order.

For an ideal `J` of `R` whose radical contains `p`, and an ideal `I` contained in this radical, it
follows that the image in `GL_n(R ⧸ J)` of the matrices which are upper unitriangular modulo `I` is
a `p`-group (`TauCeti.isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup`). For example,
`R` may be a local ring with residue field of characteristic `p`, `I` its maximal ideal and `J` a
power of `I`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- If `p` is nilpotent in `R` and the kernel of `f : R →+* S` consists of nilpotent elements, then
the kernel of `GL_n(R) → GL_n(S)` is a `p`-group. -/
theorem isPGroup_ker_map {p : ℕ} (f : R →+* S) (hf : RingHom.ker f ≤ nilradical R)
    (hp : IsNilpotent (p : R)) : IsPGroup p (map f : GL n R →* GL n S).ker := by
  rw [map_eq_unitsMap]
  have hpM : IsNilpotent (p : Matrix n n R) := by
    simpa only [map_natCast] using hp.map (algebraMap R (Matrix n n R))
  refine RingHom.isPGroup_ker_unitsMap (f.mapMatrix (m := n)) (fun M hM ↦ ?_) hpM
  -- The entries of `M` generate a finitely generated ideal of nilpotents.
  have hI : IsNilpotent (Ideal.span (Set.range fun ij : n × n ↦ M ij.1 ij.2)) := by
    rw [Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (Set.finite_range _)),
      Ideal.span_le]
    rintro _ ⟨ij, rfl⟩
    rw [RingHom.mapMatrix_apply] at hM
    exact hf (forall_mem_ker_iff_map_eq_zero.mpr hM ij.1 ij.2)
  exact isNilpotent_of_forall_apply_mem hI fun i k ↦ Ideal.subset_span ⟨(i, k), rfl⟩

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix

/-- If the ideal `I` and the natural number `p` lie in the radical of the ideal `J`, then the image
in `GL_m(R ⧸ J)` of the upper-unitriangular congruence subgroup modulo `I` is a `p`-group. -/
theorem isPGroup_map_quotientMk_upperUnitriangularCongruenceSubgroup {m R : Type*} [Fintype m]
    [LinearOrder m] [CommRing R] {I J : Ideal R} {p : ℕ} (hIJ : I ≤ J.radical)
    (hp : (p : R) ∈ J.radical) :
    IsPGroup p ((upperUnitriangularCongruenceSubgroup m I).map
      (GeneralLinearGroup.map (Ideal.Quotient.mk J))) := by
  have hnil {a : R} (ha : a ∈ J.radical) : IsNilpotent (Ideal.Quotient.mk J a) := by
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hk]⟩
  have hker : IsPGroup p
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.factor J.le_radical)).ker := by
    refine GeneralLinearGroup.isPGroup_ker_map _ (fun a ha ↦ ?_) (by simpa using hnil hp)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hnil (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  have hU : IsPGroup p (upperUnitriangularGroup m (R ⧸ J.radical)) := by
    rw [upperUnitriangularGroup_eq_unitriangularSubgroup_id]
    refine isPGroup_unitriangularSubgroup _ ?_
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem.2 hp]
    exact .zero
  refine (hU.comap_of_ker_isPGroup _ hker).to_le (Subgroup.map_le_iff_le_comap.2 fun g hg ↦ ?_)
  rw [Subgroup.mem_comap, Subgroup.mem_comap, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    Ideal.Quotient.factor_comp_mk, map_mem_upperUnitriangularGroup_iff]
  exact upperUnitriangularCongruenceSubgroup_mono hIJ hg

end TauCeti
