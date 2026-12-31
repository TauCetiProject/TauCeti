/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.Algebra.Group.AddChar.Basic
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

The main application is to the Galois group of a finite extension of local fields of residue
characteristic `p`, with `N` its wild inertia group.

## Main results

* `MonoidHom.hasInvariantLine_iff_exists_conj_GL2Borel`: an invariant line is a triangular form.
* `MonoidHom.hasInvariantLine_of_isPGroup`: a normal `p`-subgroup acting nontrivially gives an
  invariant line.
* `MonoidHom.exists_conj_GL2Borel_of_isPGroup`: the triangular form adapted to a normal
  `p`-subgroup, with the conjugation action on its additive parameter.
* `TauCeti.GL2Borel.isPGroup_iff_le_ker_diag_comp`: a subgroup embedded in the Borel subgroup is a
  `p`-group exactly when its diagonal is trivial.

## References

* H. Moon, Y. Taguchi, *Refinement of Tate's discriminant bound and non-existence theorems for mod
  `p` Galois representations*, Documenta Math. Extra Volume Kato (2003), §2.
* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.3.
-/

public section

open Matrix TauCeti

namespace MonoidHom

open GL2Borel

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
  simp only [unipotentHom_eq_conj, comp_apply, ← hc, MulAut.conjNormal_apply, map_mul, map_inv]

/-- Over a reduced ring of exponential characteristic `p`, a `p`-subgroup maps into the Borel
subgroup with trivial diagonal. -/
theorem le_ker_diag_comp_of_isPGroup [IsReduced R] {p : ℕ} [ExpChar R p] (β : G →* GL2Borel R)
    {N : Subgroup G} (hN : IsPGroup p N) : N ≤ (diag.comp β).ker := by
  intro n hn
  obtain ⟨m, hm⟩ := hN.exists_pow_pow_eq_one_map ((diag.comp β).comp N.subtype) ⟨n, hn⟩
  have hu (u : Rˣ) (h : u ^ p ^ m = 1) : u = 1 :=
    Units.ext <| eq_one_of_pow_expChar_pow_eq_one (p := p) (n := m) <| by
      simp [← Units.val_pow_eq_pow_val, h]
  exact mem_ker.2 (Prod.ext (hu _ (congrArg Prod.fst hm)) (hu _ (congrArg Prod.snd hm)))

end CommRing

end MonoidHom

namespace TauCeti.GL2Borel

/-- Over a reduced ring of characteristic `p`, a subgroup on which a homomorphism to the Borel
subgroup is injective is a `p`-group exactly when its image has trivial diagonal. -/
theorem isPGroup_iff_le_ker_diag_comp {G R : Type*} [Group G] [CommRing R] [IsReduced R] {p : ℕ}
    [Fact p.Prime] [CharP R p] {β : G →* GL2Borel R} {N : Subgroup G} (hβ : Set.InjOn β N) :
    IsPGroup p N ↔ N ≤ (diag.comp β).ker := by
  refine ⟨β.le_ker_diag_comp_of_isPGroup, fun h g ↦
    ⟨1, Subtype.ext (hβ (SetLike.coe_mem _) N.one_mem ?_)⟩⟩
  obtain ⟨b, hb⟩ := (mem_ker_diag_iff (β g)).1 (h g.property)
  simp [hb]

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
        simpa only [Units.smul_def, smul_eq_mulVec] using hc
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
  have hcomp : Representation.ofGL ρ =
      ((toLinAlgEquiv' (R := K) (n := Fin 2)).toMonoidHom.comp (Units.coeHom _)).comp ρ :=
    ext fun g ↦ LinearMap.ext fun v ↦ by simp [toLinAlgEquiv'_apply]
  have hker : (Representation.ofGL ρ).ker = ρ.ker := by
    rw [hcomp]
    exact ker_comp_of_injective ρ _ (toLinAlgEquiv'.injective.comp Units.coeHom_injective)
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
  obtain ⟨c, hc⟩ := β.exists_eq_unipotentHom_of_le_ker_diag_comp
    (β.le_ker_diag_comp_of_isPGroup hN)
  exact ⟨P, β, c, hβ, hc⟩

end MonoidHom
