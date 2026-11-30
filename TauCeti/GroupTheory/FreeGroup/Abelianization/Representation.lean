/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.Automorphism.Outer
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# The abelianization representation of `Aut(F_n)`

An automorphism `γ` of the free group `F_ι` on a finite type `ι` induces an automorphism of its
abelianization `ℤ^ι`. Its matrix `B(γ)` has as `(i, j)` entry the exponent sum of the generator
`g_i` in `γ(g_j)`, so the `j`-th column of `B(γ)` is the exponent-sum vector of `γ(g_j)`. This
gives the **abelianization representation** `B : Aut(F_ι) →* GL_ι(ℤ)`, which is surjective. Its
kernel `IA_ι` contains the inner automorphisms, so `B` descends to a surjection
`Out(F_ι) →* GL_ι(ℤ)` whose kernel is the image of `IA_ι`.

## Main definitions

* `FreeGroup.expSum`: the exponent-sum homomorphism `F_ι →* ℤ^ι`, `g_i ↦ e_i`.
* `TauCeti.FreeGroup.autMatrix`: the matrix of exponent sums of the images of the generators.
* `TauCeti.FreeGroup.autToGL`: the abelianization representation `Aut(F_ι) →* GL_ι(ℤ)`.
* `FreeGroupBasis.autToGL`: the same representation for a group with a free basis.
* `TauCeti.FreeGroup.IA`: the kernel of `autToGL`.
* `TauCeti.FreeGroup.outerAutToGL`: the induced representation `Out(F_ι) →* GL_ι(ℤ)`.

## Main results

* `FreeGroup.ker_expSum`: the kernel of `expSum` is the commutator subgroup.
* `FreeGroup.expSum_autMatrix`: `expSum (γ w) = autMatrix γ *ᵥ expSum w`.
* `TauCeti.FreeGroup.toMatrix_abelianizationMap`: `autToGL γ` is the matrix of the map that `γ`
  induces on the abelianization, in the basis of the classes of the generators.
* `FreeGroupBasis.autToGL_map`: the change-of-basis formula.
* `TauCeti.FreeGroup.autToGL_surjective`: `autToGL` is surjective.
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

/-! ### Exponent sums -/

namespace FreeGroup

variable {ι : Type*} [DecidableEq ι]

/-- The **exponent-sum homomorphism** `F_ι →* ℤ^ι`, sending the generator `g_j` to the `j`-th
standard basis vector. Its `i`-th coordinate is the exponent sum of `g_i`. -/
def expSum : FreeGroup ι →* Multiplicative (ι → ℤ) :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (Pi.single j 1)

@[simp]
theorem expSum_of (j : ι) : expSum (FreeGroup.of j) = Multiplicative.ofAdd (Pi.single j 1) := by
  simp [expSum]

/-- The exponent-sum homomorphism factors through the abelianization as the coordinate map of the
basis of the classes of the generators. -/
theorem expSum_eq_repr (w : FreeGroup ι) :
    (expSum w).toAdd =
      ⇑((FreeGroupBasis.ofFreeGroup ι).abelianizationBasis.repr
        (.ofMul (Group.Abelianization.of w))) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    rw [expSum_of, toAdd_ofAdd, ← FreeGroupBasis.abelianizationBasis_ofFreeGroup_apply,
      Module.Basis.repr_self, Finsupp.single_eq_pi_single]
  | inv_of j ih =>
    simp only [_root_.map_inv, toAdd_inv, ih, ofMul_inv, _root_.map_neg, Finsupp.coe_neg]
  | mul x y hx hy =>
    simp only [_root_.map_mul, toAdd_mul, hx, hy, ofMul_mul, _root_.map_add, Finsupp.coe_add]

/-- Every vector of `ℤ^ι`, for finite `ι`, is the exponent-sum vector of some word. -/
theorem expSum_surjective [Finite ι] : Function.Surjective (expSum (ι := ι)) := by
  intro v
  obtain ⟨x, hx⟩ := (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis.equivFun.surjective v.toAdd
  obtain ⟨w, hw⟩ := Group.Abelianization.surjective_of _ x.toMul
  refine ⟨w, Multiplicative.toAdd.injective ?_⟩
  rw [expSum_eq_repr, hw, ofMul_toMul, ← hx]
  ext i
  rw [Module.Basis.equivFun_apply]

/-- The kernel of the exponent-sum homomorphism is the commutator subgroup. -/
theorem ker_expSum : (expSum (ι := ι)).ker = commutator (FreeGroup ι) := by
  ext w
  rw [MonoidHom.mem_ker, ← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← toAdd_eq_zero,
    expSum_eq_repr, Finsupp.coe_eq_zero, LinearEquiv.map_eq_zero_iff, ofMul_eq_zero]

end FreeGroup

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

/-- `autToGL` of the automorphism inverting `g_i` is the diagonal matrix with `-1` at `i` and `1`
elsewhere. -/
theorem autToGL_invertAut (i : ι) :
    autToGL (invertAut i) = diagGL (Function.update 1 i (-1)) := by
  ext a b
  by_cases hb : b = i
  · subst hb
    by_cases ha : a = b <;> simp [ha]
  · by_cases ha : a = b <;> simp [ha, hb, Function.update_of_ne]

/-- `autToGL` of the Nielsen automorphism `g_a ↦ g_a g_b ^ n` is the transvection `1 + n E_{ba}`:
the `a`-th column becomes `e_a + n e_b`. -/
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
    have hT : Matrix.GeneralLinearGroup.det (autToGL (invertAut i)) = -1 := by
      simp [autToGL_invertAut, Finset.prod_update_of_mem]
    obtain ⟨γ, hγ⟩ := hE (x := autToGL (invertAut i) * M) (by simp [hT, h])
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

/-- The `(i, j)` entry of `b.autToGL γ` is the exponent sum of `g_i` in `b.repr (γ (b j))`. -/
@[simp]
theorem autToGL_apply (b : FreeGroupBasis ι G) (γ : MulAut G) (i j : ι) :
    (b.autToGL γ : Matrix ι ι ℤ) i j = (expSum (b.repr (γ (b j)))).toAdd i :=
  (rfl)

@[simp]
theorem autToGL_ofFreeGroup :
    (ofFreeGroup ι).autToGL = TauCeti.FreeGroup.autToGL (ι := ι) := by
  have h : (ofFreeGroup ι).repr = MulEquiv.refl _ := (rfl)
  ext γ i j
  simp [h]

/-- **Change of basis.** Moving the basis by an automorphism `δ` conjugates the representation by
`autToGL δ`. -/
theorem autToGL_map (b : FreeGroupBasis ι G) (δ γ : MulAut G) :
    (b.map δ).autToGL γ = (b.autToGL δ)⁻¹ * b.autToGL γ * b.autToGL δ := by
  rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, autToGL, autToGL,
    MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 1

end FreeGroupBasis
