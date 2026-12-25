/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.GroupTheory.FreeGroup.Basis

/-!
# The abelianization representation of `Aut(F_n)`

An automorphism `γ` of the free group `F_ι` on a finite type `ι` induces an automorphism of its
abelianization `ℤ^ι`. Its matrix `B(γ)` has as `(i, j)` entry the exponent sum of the generator
`g_i` in `γ(g_j)`, so the `j`-th column of `B(γ)` is the exponent-sum vector of `γ(g_j)`. This
gives the **abelianization representation** `B : Aut(F_ι) →* GL_ι(ℤ)`, which is surjective. Its
kernel `IA_ι` contains the inner automorphisms, so `B` descends to a surjection
`Out(F_ι) →* GL_ι(ℤ)` whose kernel is the image of `IA_ι`.

## Main definitions

* `FreeGroup.expSum` (in `TauCeti.GroupTheory.FreeGroup.Abelianization.Basic`): the
  exponent-sum homomorphism `F_ι →* ℤ^ι`, `g_i ↦ e_i`.
* `TauCeti.FreeGroup.autMatrix`: the matrix of exponent sums of the images of the generators.
* `TauCeti.FreeGroup.autToGL`: the abelianization representation `Aut(F_ι) →* GL_ι(ℤ)`.
* `FreeGroupBasis.autToGL`: the same representation for a group with a free basis.
* `TauCeti.FreeGroup.IA`: the kernel of `autToGL`.
* `TauCeti.FreeGroup.outerAutToGL`: the induced representation `Out(F_ι) →* GL_ι(ℤ)`.

## Main results

* `FreeGroup.expSum_autMatrix`: `expSum (γ w) = autMatrix γ *ᵥ expSum w`.
* `TauCeti.FreeGroup.toMatrix_abelianizationMap`: `autToGL γ` is the matrix of the map that `γ`
  induces on the abelianization, in the basis of the classes of the generators.
* `TauCeti.FreeGroup.lift_comp_mulAut`: automorphisms act on homomorphisms from `F_ι` to a ring
  through row vectors on the right, `ψ_v ∘ γ = ψ_{v ᵥ* B(γ)}`.
* `TauCeti.FreeGroup.autMatrix_permAut`: `B` sends a permutation of the generators to its
  permutation matrix.
* `TauCeti.FreeGroup.det_autToGL_permAut`, `TauCeti.FreeGroup.det_autToGL_invertAut`: the
  determinants of `B` on a permutation of the generators and on the inversion of one generator.
* `FreeGroupBasis.autToGL_map`: the change-of-basis formula.
* `TauCeti.FreeGroup.autToGL_surjective`: `autToGL` is surjective.
* `TauCeti.FreeGroup.mem_IA_iff_forall_inv_mul_mem_commutator`: `γ ∈ IA_ι` exactly when
  `g_j⁻¹ γ(g_j)` lies in the commutator subgroup for every `j`.
* `FreeGroup.conj_mem_IA`: inner automorphisms lie in `IA_ι`.
* `TauCeti.FreeGroup.outerAutToGL_surjective`: `Out(F_ι) →* GL_ι(ℤ)` is surjective.
* `TauCeti.FreeGroup.ker_outerAutToGL`: the kernel of `Out(F_ι) →* GL_ι(ℤ)` is the image of
  `IA_ι`.

## References

* J. Breitner, *Loop subgroups of `F_r` and the image of their stabilizer subgroups in
  `GL_r(ℤ)`*, Israel J. Math. 191 (2012), 545–557, Definition 9 and the proof of Proposition 18.
* The definitions and proofs are ported and adapted from J. Breitner's formalization of that
  paper, https://github.com/nomeata/lean-loop-subgroups (`LoopSubgroups/FreeGroup.lean`,
  `LoopSubgroups/General.lean`, `LoopSubgroups/Excluded.lean`, commit `a4bb7de`), released under
  the Apache 2.0 license.
-/

public section

open Matrix TauCeti

/-! ### The matrix of an automorphism -/

namespace TauCeti.FreeGroup

open _root_.FreeGroup

variable {ι : Type*} [DecidableEq ι]

/-- The matrix of exponent sums of an automorphism `γ`: its `(i, j)` entry is the exponent sum of
`g_i` in `γ(g_j)`, so its `j`-th column is `expSum (γ g_j)`. -/
def autMatrix (γ : MulAut (_root_.FreeGroup ι)) : Matrix ι ι ℤ :=
  Matrix.of fun i j => (expSum (γ (.of j))).toAdd i

@[simp]
theorem autMatrix_apply (γ : MulAut (_root_.FreeGroup ι)) (i j : ι) :
    autMatrix γ i j = (expSum (γ (.of j))).toAdd i :=
  (rfl)

theorem autMatrix_one : autMatrix (1 : MulAut (_root_.FreeGroup ι)) = 1 := by
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

end TauCeti.FreeGroup

namespace FreeGroup

open TauCeti.FreeGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The transformation formula.** The exponent-sum vector of `γ w` is the matrix of `γ` applied
to the exponent-sum vector of `w`. -/
theorem expSum_autMatrix (γ : MulAut (FreeGroup ι)) (w : FreeGroup ι) :
    (expSum (γ w)).toAdd = autMatrix γ *ᵥ (expSum w).toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => ext i; simp [mulVec, dotProduct, Pi.single_apply]
  | inv_of j ih => simp only [_root_.map_inv, toAdd_inv, ih, mulVec_neg]
  | mul x y hx hy => simp only [_root_.map_mul, toAdd_mul, hx, hy, mulVec_add]

end FreeGroup

namespace TauCeti.FreeGroup

open _root_.FreeGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem autMatrix_mul (γ δ : MulAut (_root_.FreeGroup ι)) :
    autMatrix (γ * δ) = autMatrix γ * autMatrix δ := by
  ext i j
  have := congrFun (expSum_autMatrix γ (δ (.of j))) i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this

/-- The matrix of the automorphism permuting the generators by `σ` is the permutation matrix
with its `1` in position `(σ j, j)`. -/
@[simp]
theorem autMatrix_permAut (σ : Equiv.Perm ι) :
    autMatrix (permAut σ) = Matrix.permMatrixHom σ := by
  ext i j
  simp [PEquiv.toMatrix_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- **The abelianization representation** `B : Aut(F_ι) →* GL_ι(ℤ)`: the `(i, j)` entry of
`autToGL γ` is the exponent sum of `g_i` in `γ(g_j)`. -/
def autToGL : MulAut (_root_.FreeGroup ι) →* GL ι ℤ :=
  MonoidHom.toHomUnits
    { toFun := autMatrix
      map_one' := autMatrix_one
      map_mul' := autMatrix_mul }

@[simp]
theorem coe_autToGL (γ : MulAut (_root_.FreeGroup ι)) :
    (autToGL γ : Matrix ι ι ℤ) = autMatrix γ :=
  (rfl)

/-- `autToGL γ` is the matrix, in the basis of the classes of the generators, of the
automorphism that `γ` induces on the abelianization. -/
theorem toMatrix_abelianizationMap (γ : MulAut (_root_.FreeGroup ι)) :
    LinearMap.toMatrix (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis
        (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis
        (Group.Abelianization.map
          (γ : _root_.FreeGroup ι →* _root_.FreeGroup ι)).toAdditive.toIntLinearMap =
      autToGL γ := by
  ext i j
  rw [LinearMap.toMatrix_apply, coe_autToGL, autMatrix_apply, expSum_eq_repr,
    FreeGroupBasis.abelianizationBasis_ofFreeGroup_apply]
  simp [Group.Abelianization.map_of]

/-- **Automorphisms act on homomorphisms to a ring through row vectors on the right.** For
`v : ι → R`, let `ψ_v : F_ι →* Multiplicative R` send `g_i` to `v i`. Then
`ψ_v ∘ γ = ψ_{v ᵥ* B(γ)}`, where the integer matrix `B(γ)` is mapped to `R`; for `R = ℤ` the map
is the identity. -/
theorem lift_comp_mulAut {R : Type*} [Ring R] (v : ι → R) (γ : MulAut (_root_.FreeGroup ι)) :
    (lift fun i => Multiplicative.ofAdd (v i)).comp
        (γ : _root_.FreeGroup ι →* _root_.FreeGroup ι) =
      lift fun j => Multiplicative.ofAdd ((v ᵥ* (autToGL γ : Matrix ι ι ℤ).map Int.cast) j) := by
  refine ext_hom _ _ fun j => ?_
  rw [MonoidHom.comp_apply, lift_apply_eq_prod_zpow, lift_apply_of,
    ← Multiplicative.toAdd.injective.eq_iff]
  simp [vecMul, dotProduct, toAdd_prod, Int.cast_comm]

/-- `autToGL` of the automorphism inverting `g_i` is the diagonal matrix with `-1` at `i` and `1`
elsewhere. -/
@[simp]
theorem autToGL_invertAut (i : ι) :
    autToGL (invertAut i) = GeneralLinearGroup.diagonal (Function.update 1 i (-1)) := by
  ext a b
  by_cases hb : b = i
  · subst hb
    by_cases ha : a = b <;> simp [ha]
  · by_cases ha : a = b <;> simp [ha, hb, Function.update_of_ne]

/-- `autToGL` of the Nielsen automorphism `g_a ↦ g_a g_b ^ n` is the transvection `1 + n E_{ba}`:
the `a`-th column becomes `e_a + n e_b`. -/
@[simp]
theorem autToGL_nielsenMul {a b : ι} (hab : a ≠ b) (n : ℤ) :
    autToGL (nielsenMul a b hab n) = transvectionUnit hab.symm n := by
  ext i j
  rw [coe_autToGL, autMatrix_apply, coe_transvectionUnit_eq_one_add_single]
  by_cases hj : j = a
  · subst hj
    simp [Pi.single_apply, Matrix.one_apply, Matrix.single_apply]
    grind
  · simp [hj, Pi.single_apply, Matrix.one_apply, Matrix.single_apply]
    grind

/-- `autToGL` of a permutation of the generators has determinant the sign of the permutation. -/
@[simp]
theorem det_autToGL_permAut (σ : Equiv.Perm ι) :
    Matrix.GeneralLinearGroup.det (autToGL (permAut σ)) = Equiv.Perm.sign σ := by
  ext
  simp [Matrix.GeneralLinearGroup.val_det_apply]

/-- `autToGL` of the inversion of one generator has determinant `-1`. -/
theorem det_autToGL_invertAut (i : ι) :
    Matrix.GeneralLinearGroup.det (autToGL (invertAut i)) = -1 := by
  simp [Finset.prod_update_of_mem]

/-- **`B` is surjective.** -/
theorem autToGL_surjective : Function.Surjective (autToGL (ι := ι)) := by
  have hE : elementarySubgroup ι ℤ ≤ (autToGL (ι := ι)).range := by
    rw [elementarySubgroup_le_iff]
    intro i j hij c
    exact ⟨nielsenMul j i hij.symm c, autToGL_nielsenMul hij.symm c⟩
  rw [elementarySubgroup_eq_ker_det_of_closure_eq_top
    Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top] at hE
  intro M
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det M) with h | h
  · exact hE h
  · have : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply] at h
    obtain ⟨i⟩ := this
    obtain ⟨γ, hγ⟩ := hE (x := autToGL (invertAut i) * M) (by
      rw [MonoidHom.mem_ker, _root_.map_mul, det_autToGL_invertAut, h]
      simp)
    refine ⟨invertAut i * γ, ?_⟩
    rw [_root_.map_mul, hγ, ← mul_assoc, ← _root_.map_mul, invertAut_mul_self, _root_.map_one,
      one_mul]

/-! ### The kernel `IA` and the outer automorphism group -/

/-- The kernel `IA_ι` of the abelianization representation: the automorphisms acting trivially
on the abelianization. -/
def IA (ι : Type*) [DecidableEq ι] [Fintype ι] : Subgroup (MulAut (_root_.FreeGroup ι)) :=
  (autToGL (ι := ι)).ker

theorem IA_eq_ker : IA ι = (autToGL (ι := ι)).ker :=
  (rfl)

@[simp]
theorem mem_IA_iff {γ : MulAut (_root_.FreeGroup ι)} : γ ∈ IA ι ↔ autToGL γ = 1 := by
  rw [IA_eq_ker, MonoidHom.mem_ker]

/-- An automorphism lies in `IA_ι` exactly when it moves each generator `g_j` only by an element
of the commutator subgroup: `g_j⁻¹ γ(g_j) ∈ [F_ι, F_ι]` for every `j`. -/
theorem mem_IA_iff_forall_inv_mul_mem_commutator {γ : MulAut (_root_.FreeGroup ι)} :
    γ ∈ IA ι ↔ ∀ j, (FreeGroup.of j)⁻¹ * γ (.of j) ∈ commutator (_root_.FreeGroup ι) := by
  simp only [← ker_expSum, MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, inv_mul_eq_one,
    mem_IA_iff, Units.ext_iff, coe_autToGL, Units.val_one]
  rw [← Matrix.ext_iff, forall_comm]
  refine forall_congr' fun j => ?_
  rw [← Multiplicative.toAdd.injective.eq_iff, expSum_of, toAdd_ofAdd, funext_iff]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

instance : (IA ι).Normal := by
  rw [IA_eq_ker]
  exact MonoidHom.normal_ker _

end TauCeti.FreeGroup

namespace FreeGroup

open TauCeti.FreeGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Inner automorphisms act trivially on the abelianization. -/
theorem conj_mem_IA (g : FreeGroup ι) : MulAut.conj g ∈ IA ι := by
  rw [mem_IA_iff]
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

end FreeGroup

namespace TauCeti.FreeGroup

open _root_.FreeGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The abelianization representation of the outer automorphism group,
`Out(F_ι) →* GL_ι(ℤ)`. -/
def outerAutToGL : OuterAut (_root_.FreeGroup ι) →* GL ι ℤ :=
  QuotientGroup.lift _ autToGL <| by
    rintro _ ⟨g, rfl⟩
    exact conj_mem_IA g

@[simp]
theorem outerAutToGL_mk (γ : MulAut (_root_.FreeGroup ι)) :
    outerAutToGL (γ : OuterAut (_root_.FreeGroup ι)) = autToGL γ :=
  (rfl)

/-- The abelianization representation of `Out(F_ι)` is surjective. -/
theorem outerAutToGL_surjective : Function.Surjective (outerAutToGL (ι := ι)) := by
  intro M
  obtain ⟨γ, rfl⟩ := autToGL_surjective M
  exact ⟨γ, outerAutToGL_mk γ⟩

/-- The kernel of `Out(F_ι) →* GL_ι(ℤ)` is the image of `IA_ι`. -/
theorem ker_outerAutToGL : (outerAutToGL (ι := ι)).ker = (IA ι).map OuterAut.mk := by
  rw [outerAutToGL, QuotientGroup.ker_lift, IA_eq_ker]

end TauCeti.FreeGroup

/-! ### Groups with a free basis -/

namespace FreeGroupBasis

open FreeGroup TauCeti.FreeGroup

variable {ι G : Type*} [DecidableEq ι] [Fintype ι] [Group G]

/-- The abelianization representation `Aut(G) →* GL_ι(ℤ)` of a group with a free basis `b`. -/
def autToGL (b : FreeGroupBasis ι G) : MulAut G →* GL ι ℤ :=
  TauCeti.FreeGroup.autToGL.comp (MulAut.congr b.repr).toMonoidHom

/-- Transport from the standard free group along the coordinate isomorphism of `b`. -/
theorem autToGL_def (b : FreeGroupBasis ι G) :
    b.autToGL = TauCeti.FreeGroup.autToGL.comp (MulAut.congr b.repr).toMonoidHom :=
  (rfl)

/-- The `(i, j)` entry of `b.autToGL γ` is the exponent sum of `g_i` in `b.repr (γ (b j))`. -/
@[simp]
theorem autToGL_apply (b : FreeGroupBasis ι G) (γ : MulAut G) (i j : ι) :
    (b.autToGL γ : Matrix ι ι ℤ) i j = (expSum (b.repr (γ (b j)))).toAdd i :=
  (rfl)

@[simp]
theorem autToGL_ofFreeGroup :
    (ofFreeGroup ι).autToGL = TauCeti.FreeGroup.autToGL (ι := ι) := by
  ext γ i j
  simp

/-- **Change of basis.** Moving the basis by an automorphism `δ` conjugates the representation by
`autToGL δ`. -/
theorem autToGL_map (b : FreeGroupBasis ι G) (δ γ : MulAut G) :
    (b.map δ).autToGL γ = (b.autToGL δ)⁻¹ * b.autToGL γ * b.autToGL δ := by
  rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, autToGL, autToGL,
    MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact congrArg TauCeti.FreeGroup.autToGL <| MulEquiv.ext fun x => by
    simp [FreeGroupBasis.map, MulAut.congr_apply]

end FreeGroupBasis
