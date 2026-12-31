/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
import Mathlib.Algebra.CharP.Reduced
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.Unipotent.FinTwo

/-!
# Triangular form of two-dimensional matrix representations

A representation `ρ : G →* GL (Fin 2) K` over a field has an invariant line exactly when it is
conjugate to a homomorphism `β` into the Borel subgroup `TauCeti.GL2Borel K` of upper triangular
matrices. In characteristic `p` this happens as soon as `G` has a normal `p`-subgroup `N` on which
`ρ` is nontrivial: the vectors fixed by `N` form a line, and `G` preserves it.

In triangular form the subgroup `N` consists of matrices `!![1, c n; 0, 1]`, because a field of
characteristic `p` has no nontrivial `p`-power roots of unity. The parameter `c` is a homomorphism
to the additive group of `K`, and conjugation by `g` multiplies it by the ratio `ψ₁ g / ψ₂ g` of the
two diagonal characters. When `ρ` is faithful, the elements with trivial diagonal form the largest
`p`-subgroup of `G`.

A central element of `N` on which `ρ` is nontrivial forces the diagonal ratio to be trivial, and
then the image is commutative. So a noncommutative group with a faithful two-dimensional
representation in characteristic `p` has no central element of order `p`. For `p = 2` it has no
normal subgroup of order two.

The main application is to the Galois group of a finite extension of local fields of residue
characteristic `p`, with `N` its wild inertia group.

## Main results

* `MonoidHom.hasInvariantLine_iff_exists_conj_GL2Borel`: an invariant line is a triangular form.
* `MonoidHom.hasInvariantLine_of_isPGroup`: a normal `p`-subgroup acting nontrivially gives an
  invariant line.
* `MonoidHom.exists_conj_GL2Borel_of_isPGroup`: the triangular form adapted to a normal
  `p`-subgroup, with the conjugation action on its additive parameter.
* `TauCeti.GL2Borel.isPGroup_iff_le_ker_diag_comp`: the `p`-subgroups of a group embedded in the
  Borel subgroup are the subgroups with trivial diagonal.
* `MonoidHom.isMulCommutative_of_mem_center_of_orderOf_eq`: a faithful two-dimensional
  representation in characteristic `p` of a group with a central element of order `p` has
  commutative source.
* `MonoidHom.isMulCommutative_of_normal_of_natCard_eq_two`: the consequence for normal subgroups of
  order two in characteristic two.

## References

* H. Moon, Y. Taguchi, *Refinement of Tate's discriminant bound and non-existence theorems for mod
  `p` Galois representations*, Documenta Math. Extra Volume Kato (2003), §2.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.3.
-/

public section

open Matrix TauCeti

namespace TauCeti.GL2Borel

section CommRing

variable {G R : Type*} [Group G] [CommRing R]

/-- Let `β` be a homomorphism into the Borel subgroup and `N` a normal subgroup on which its
diagonal is trivial. Then `β` maps `n ∈ N` to `!![1, c n; 0, 1]` for a homomorphism `c` to the
additive group of `R`, and conjugation by `g` multiplies `c` by the ratio of the two diagonal
entries of `β g`. -/
theorem exists_eq_unipotentHom_of_le_ker_diag_comp (β : G →* GL2Borel R) {N : Subgroup G}
    [N.Normal] (hN : N ≤ (diag.comp β).ker) :
    ∃ c : N →* Multiplicative R, (∀ n : N, β n = unipotentHom (c n).toAdd) ∧
      ∀ (g : G) (n : N), (c (MulAut.conjNormal g n)).toAdd =
        (((diag (β g)).1 / (diag (β g)).2 : Rˣ) : R) * (c n).toAdd := by
  let u : N →* upperUnitriangularGroup (Fin 2) R :=
    ((GL2Borel R).subtype.comp (β.comp N.subtype)).codRestrict _ fun n ↦ by
      obtain ⟨b, hb⟩ := (mem_ker_diag_iff (β n)).1 (hN n.property)
      simpa [hb] using UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup b
  have hc (n : N) : β n = unipotentHom (UpperUnitriangularGroup.finTwoCoord (u n)).toAdd := by
    refine Subtype.ext ?_
    rw [coe_unipotentHom, UpperUnitriangularGroup.upperRightHom_toAdd_finTwoCoord]
    simp [u]
  refine ⟨UpperUnitriangularGroup.finTwoCoord.comp u, hc, fun g n ↦ unipotentHom_injective ?_⟩
  rw [unipotentHom_eq_conj, MonoidHom.comp_apply, MonoidHom.comp_apply, ← hc, ← hc,
    MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

end CommRing

variable {G K : Type*} [Group G] [Field K] {p : ℕ}

/-- In exponential characteristic `p`, a `p`-subgroup maps into the Borel subgroup with trivial
diagonal. -/
theorem le_ker_diag_comp_of_isPGroup [ExpChar K p] (β : G →* GL2Borel K) {N : Subgroup G}
    (hN : IsPGroup p N) : N ≤ (diag.comp β).ker := by
  intro n hn
  obtain ⟨m, hm⟩ := hN.exists_pow_pow_eq_one_map ((diag.comp β).comp N.subtype) ⟨n, hn⟩
  have hu (u : Kˣ) (h : u ^ p ^ m = 1) : u = 1 := by
    have h' : (u : K) ^ (p ^ m * 1) = 1 := by
      rw [mul_one, ← Units.val_pow_eq_pow_val, h, Units.val_one]
    rw [ExpChar.pow_prime_pow_mul_eq_one_iff, pow_one] at h'
    exact Units.ext h'
  exact MonoidHom.mem_ker.2 (Prod.ext (hu _ (congrArg Prod.fst hm)) (hu _ (congrArg Prod.snd hm)))

/-- In characteristic `p`, the `p`-subgroups of a group embedded in the Borel subgroup are exactly
the subgroups with trivial diagonal. -/
theorem isPGroup_iff_le_ker_diag_comp [Fact p.Prime] [CharP K p] {β : G →* GL2Borel K}
    (hβ : Function.Injective β) {N : Subgroup G} : IsPGroup p N ↔ N ≤ (diag.comp β).ker := by
  refine ⟨le_ker_diag_comp_of_isPGroup β, fun h g ↦ ⟨1, Subtype.ext (hβ ?_)⟩⟩
  obtain ⟨b, hb⟩ := (mem_ker_diag_iff (β g)).1 (h g.property)
  rw [pow_one, Subgroup.coe_pow, map_pow, hb, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one, Subgroup.coe_one, map_one]

end TauCeti.GL2Borel

namespace MonoidHom

variable {G K : Type*} [Field K]

/-- **Triangular form.** A two-dimensional matrix representation over a field has an invariant line
exactly when some conjugate of it takes values in the Borel subgroup of upper triangular
matrices. -/
theorem hasInvariantLine_iff_exists_conj_GL2Borel [Monoid G] {ρ : G →* GL (Fin 2) K} :
    ρ.HasInvariantLine ↔ ∃ (P : GL (Fin 2) K) (β : G →* GL2Borel K),
      ∀ g, (β g : GL (Fin 2) K) = P⁻¹ * ρ g * P := by
  constructor
  · intro h
    obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_eq_smul.1 h
    obtain ⟨P, hP⟩ := exists_smul_eq_of_ne_zero
      (v := Pi.single (0 : Fin 2) (1 : K)) (by simp) hv
    refine ⟨P, ((MulAut.conj P⁻¹ : GL (Fin 2) K →* GL (Fin 2) K).comp ρ).codRestrict
      (GL2Borel K) fun g ↦ GL2Borel.mem_iff.2 ?_, fun g ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hρ g
      have h : (P⁻¹ * ρ g * P) • Pi.single (0 : Fin 2) (1 : K) = c • Pi.single 0 1 := by
        rw [mul_smul, mul_smul, hP, inv_smul_eq_iff, smul_comm, hP]
        exact hc
      simpa [Units.smul_def, smul_eq_mulVec] using congrFun h 1
    · simp
  · rintro ⟨P, β, hβ⟩
    refine (hasInvariantLine_conj_iff P⁻¹).1
      (hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨Pi.single 0 1, by simp, fun g ↦
        ⟨(β g : GL (Fin 2) K) 0 0, ?_⟩⟩)
    have hg : ((MulAut.conj P⁻¹ : GL (Fin 2) K →* GL (Fin 2) K).comp ρ) g = β g := by
      rw [hβ, comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, inv_inv]
    rw [hg]
    ext i
    fin_cases i <;> simp

variable [Group G] {ρ : G →* GL (Fin 2) K} {p : ℕ}

/-- In exponential characteristic `p`, a two-dimensional representation that is nontrivial on a
normal `p`-subgroup has an invariant line: the vectors fixed by that subgroup form one. -/
theorem hasInvariantLine_of_isPGroup [ExpChar K p] {N : Subgroup G} [N.Normal]
    (hN : IsPGroup p N) (hne : ¬ N ≤ ρ.ker) : ρ.HasInvariantLine := by
  have hker : (Representation.ofGL ρ).ker = ρ.ker := by
    ext g
    rw [mem_ker, mem_ker, Representation.ofGL_apply, Units.ext_iff, Units.val_one,
      ← toLin'.injective.eq_iff, toLin'_apply' 1, mulVecLin_one, Module.End.one_eq_id]
  obtain ⟨L, ⟨hL, hs⟩, -⟩ :=
    (Representation.ofGL ρ).existsUnique_stable_line_normalizer_of_isPGroup (by simp) hN
      (by rwa [ne_eq, Representation.comp_subtype_eq_trivial_iff, hker])
  rw [Subgroup.normalizer_eq_top] at hs
  exact hasInvariantLine_iff.2 ⟨L, hL, fun g v hv ↦ by simpa using hs g (Subgroup.mem_top g) hv⟩

/-- **Triangular form adapted to a normal `p`-subgroup.** Let `ρ` be a two-dimensional
representation in exponential characteristic `p` that is nontrivial on a normal `p`-subgroup `N`.
In a suitable basis `ρ` is upper triangular, `N` acts by the matrices `!![1, c n; 0, 1]` for a
homomorphism `c` to the additive group of the field, and conjugation by `g` multiplies `c` by the
ratio of the two diagonal entries at `g`. -/
theorem exists_conj_GL2Borel_of_isPGroup [ExpChar K p] {N : Subgroup G} [N.Normal]
    (hN : IsPGroup p N) (hne : ¬ N ≤ ρ.ker) :
    ∃ (P : GL (Fin 2) K) (β : G →* GL2Borel K) (c : N →* Multiplicative K),
      (∀ g, (β g : GL (Fin 2) K) = P⁻¹ * ρ g * P) ∧
      (∀ n : N, β n = GL2Borel.unipotentHom (c n).toAdd) ∧
      ∀ (g : G) (n : N), (c (MulAut.conjNormal g n)).toAdd =
        (((GL2Borel.diag (β g)).1 / (GL2Borel.diag (β g)).2 : Kˣ) : K) * (c n).toAdd := by
  obtain ⟨P, β, hβ⟩ := hasInvariantLine_iff_exists_conj_GL2Borel.1
    (hasInvariantLine_of_isPGroup hN hne)
  obtain ⟨c, hc⟩ := GL2Borel.exists_eq_unipotentHom_of_le_ker_diag_comp β
    (GL2Borel.le_ker_diag_comp_of_isPGroup β hN)
  exact ⟨P, β, c, hβ, hc⟩

/-- **A central element of order `p`.** If a group with a central element of order `p` has a
faithful two-dimensional representation in characteristic `p`, then it is commutative: conjugation
fixes the parameter of the central element, so the two diagonal characters agree. -/
theorem isMulCommutative_of_mem_center_of_orderOf_eq [Fact p.Prime] [CharP K p]
    (hρ : Function.Injective ρ) {z : G} (hz : z ∈ Subgroup.center G) (hp : orderOf z = p) :
    IsMulCommutative G := by
  have hz1 : z ≠ 1 := fun h ↦ (Fact.out : p.Prime).ne_one (by rw [← hp, h, orderOf_one])
  have : (Subgroup.zpowers z).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hz)
  obtain ⟨P, β, c, hβ, hc, hconj⟩ := exists_conj_GL2Borel_of_isPGroup (ρ := ρ) (p := p)
    (N := Subgroup.zpowers z) (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hp, pow_one]))
    (by rwa [(ker_eq_bot_iff ρ).2 hρ, le_bot_iff, Subgroup.zpowers_eq_bot])
  have hβi : Function.Injective β := fun g h hgh ↦ hρ (by
    simpa [hβ] using congrArg Subtype.val hgh)
  let n : Subgroup.zpowers z := ⟨z, Subgroup.mem_zpowers z⟩
  have hcn : (c n).toAdd ≠ 0 := fun h ↦ hz1 (hβi (by
    rw [show z = n from rfl, hc, h, AddChar.map_zero_eq_one, map_one]))
  have hdiag (g : G) : (GL2Borel.diag (β g)).1 = (GL2Borel.diag (β g)).2 := by
    have hgn : MulAut.conjNormal g n = n := Subtype.ext (by
      rw [MulAut.conjNormal_apply, Subgroup.mem_center_iff.1 hz g, mul_inv_cancel_right])
    have h := hconj g n
    rw [hgn] at h
    exact div_eq_one.1 (Units.ext (mul_right_cancel₀ hcn (by rw [← h, Units.val_one, one_mul])))
  exact .of_comm fun g h ↦ hβi (by
    rw [map_mul, map_mul, GL2Borel.commute_of_diag_fst_eq_snd (hdiag g) (hdiag h)])

/-- In characteristic two, a group with a faithful two-dimensional representation and a normal
subgroup of order two is commutative. -/
theorem isMulCommutative_of_normal_of_natCard_eq_two [CharP K 2] (hρ : Function.Injective ρ)
    {H : Subgroup G} [H.Normal] (hH : Nat.card H = 2) : IsMulCommutative G := by
  -- The nontrivial element of `H` is the only one, so every conjugation fixes it.
  obtain ⟨z, hz, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).1 hH
  refine isMulCommutative_of_mem_center_of_orderOf_eq (p := 2) hρ (z := z)
    (Subgroup.mem_center_iff.2 fun g ↦ ?_) ?_
  · have h := congrArg Subtype.val (huniq (MulAut.conjNormal g z) (by simpa using hz))
    rwa [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul] at h
  · rw [Subgroup.orderOf_coe]
    exact orderOf_eq_prime (by rw [← hH, pow_card_eq_one']) hz

end MonoidHom
