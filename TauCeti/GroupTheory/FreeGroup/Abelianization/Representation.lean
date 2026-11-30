/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.GroupTheory.Automorphism.Outer
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
public import TauCeti.GroupTheory.FreeGroup.Nielsen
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
* `FreeGroup.invAt`: the automorphism inverting one generator and fixing the others.
* `FreeGroup.autMatrix`: the matrix of exponent sums of the images of the generators.
* `FreeGroup.autToGL`: the abelianization representation `Aut(F_ι) →* GL_ι(ℤ)`.
* `FreeGroupBasis.autToGL`: the same representation for a group with a free basis.
* `FreeGroup.IA`: the kernel of `autToGL`.
* `FreeGroup.outerAutToGL`: the induced representation `Out(F_ι) →* GL_ι(ℤ)`.

## Main results

* `FreeGroup.ker_expSum`: the kernel of `expSum` is the commutator subgroup.
* `FreeGroup.expSum_autMatrix`: `expSum (γ w) = autMatrix γ *ᵥ expSum w`.
* `FreeGroup.toMatrix_abelianizationMap`: `autToGL γ` is the matrix of the map that `γ`
  induces on the abelianization, in the basis of the classes of the generators.
* `FreeGroupBasis.autToGL_map`: the change-of-basis formula.
* `FreeGroup.autToGL_surjective`: `autToGL` is surjective.
* `FreeGroup.conj_mem_IA`: inner automorphisms lie in `IA_ι`.
* `FreeGroup.ker_outerAutToGL`: the kernel of `Out(F_ι) →* GL_ι(ℤ)` is the image of
  `IA_ι`.

## References

* J. Breitner, *Loop subgroups of `F_r` and the image of their stabilizer subgroups in
  `GL_r(ℤ)`*, Israel J. Math. 191 (2012), 545–557, Definition 9 and the proof of Proposition 18.
-/

public section

open Matrix TauCeti

namespace FreeGroup

variable {ι : Type*} [DecidableEq ι]

/-! ### Exponent sums -/

/-- The **exponent-sum homomorphism** `F_ι →* ℤ^ι`, sending the generator `g_j` to the `j`-th
standard basis vector. Its `i`-th coordinate is the exponent sum of `g_i`. -/
@[expose] def expSum : FreeGroup ι →* Multiplicative (ι → ℤ) :=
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
    have := (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis_apply j
    rw [FreeGroupBasis.ofFreeGroup_apply] at this
    rw [expSum_of, toAdd_ofAdd, ← this, Module.Basis.repr_self, Finsupp.single_eq_pi_single]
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

/-! ### Inverting one generator -/

/-- The automorphism of `F_ι` inverting the generator `g_i` and fixing the others. -/
@[expose] def invAt (i : ι) : MulAut (FreeGroup ι) :=
  let f : FreeGroup ι →* FreeGroup ι :=
    FreeGroup.lift fun k => if k = i then (FreeGroup.of i)⁻¹ else FreeGroup.of k
  have hf : f.comp f = MonoidHom.id (FreeGroup ι) :=
    FreeGroup.ext_hom _ _ fun k => by by_cases hk : k = i <;> simp [f, hk]
  MonoidHom.toMulEquiv f f hf hf

@[simp]
theorem invAt_of_self (i : ι) : invAt i (FreeGroup.of i) = (FreeGroup.of i)⁻¹ := by
  simp [invAt]

theorem invAt_of_of_ne {i k : ι} (hk : k ≠ i) : invAt i (FreeGroup.of k) = FreeGroup.of k := by
  simp [invAt, hk]

@[simp]
theorem invAt_mul_self (i : ι) : invAt i * invAt i = 1 :=
  MulEquiv.toMonoidHom_injective <| FreeGroup.ext_hom _ _ fun k => by
    by_cases hk : k = i
    · subst hk; simp
    · simp [invAt_of_of_ne hk]

/-! ### The matrix of an automorphism -/

/-- The matrix of exponent sums of an automorphism `γ`: its `(i, j)` entry is the exponent sum of
`g_i` in `γ(g_j)`, so its `j`-th column is `expSum (γ g_j)`. -/
@[expose] def autMatrix (γ : MulAut (FreeGroup ι)) : Matrix ι ι ℤ :=
  Matrix.of fun i j => (expSum (γ (FreeGroup.of j))).toAdd i

@[simp]
theorem autMatrix_apply (γ : MulAut (FreeGroup ι)) (i j : ι) :
    autMatrix γ i j = (expSum (γ (FreeGroup.of j))).toAdd i :=
  rfl

theorem autMatrix_one : autMatrix (1 : MulAut (FreeGroup ι)) = 1 := by
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

variable [Fintype ι]

/-- **The transformation formula.** The exponent-sum vector of `γ w` is the matrix of `γ` applied
to the exponent-sum vector of `w`. -/
theorem expSum_autMatrix (γ : MulAut (FreeGroup ι)) (w : FreeGroup ι) :
    (expSum (γ w)).toAdd = autMatrix γ *ᵥ (expSum w).toAdd := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j => ext i; simp [mulVec, dotProduct, Pi.single_apply]
  | inv_of j ih => simp only [_root_.map_inv, toAdd_inv, ih, mulVec_neg]
  | mul x y hx hy => simp only [_root_.map_mul, toAdd_mul, hx, hy, mulVec_add]

theorem autMatrix_mul (γ δ : MulAut (FreeGroup ι)) :
    autMatrix (γ * δ) = autMatrix γ * autMatrix δ := by
  ext i j
  have := congrFun (expSum_autMatrix γ (δ (FreeGroup.of j))) i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this

/-- **The abelianization representation** `B : Aut(F_ι) →* GL_ι(ℤ)`: the `(i, j)` entry of
`autToGL γ` is the exponent sum of `g_i` in `γ(g_j)`. -/
@[expose] def autToGL : MulAut (FreeGroup ι) →* GL ι ℤ :=
  MonoidHom.toHomUnits
    { toFun := autMatrix
      map_one' := autMatrix_one
      map_mul' := autMatrix_mul }

@[simp]
theorem coe_autToGL (γ : MulAut (FreeGroup ι)) : (autToGL γ : Matrix ι ι ℤ) = autMatrix γ :=
  rfl

/-- `autToGL γ` is the matrix, in the basis of the classes of the generators, of the
automorphism that `γ` induces on the abelianization. -/
theorem toMatrix_abelianizationMap (γ : MulAut (FreeGroup ι)) :
    LinearMap.toMatrix (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis
        (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis
        (Group.Abelianization.map (γ : FreeGroup ι →* FreeGroup ι)).toAdditive.toIntLinearMap =
      autToGL γ := by
  ext i j
  have := (FreeGroupBasis.ofFreeGroup ι).abelianizationBasis_apply j
  rw [FreeGroupBasis.ofFreeGroup_apply] at this
  rw [LinearMap.toMatrix_apply, coe_autToGL, autMatrix_apply, expSum_eq_repr, this]
  rfl

/-- `autToGL` of the automorphism inverting `g_i` is the diagonal matrix with `-1` at `i` and `1`
elsewhere. -/
theorem autToGL_invAt (i : ι) : autToGL (invAt i) = diagGL (Function.update 1 i (-1)) := by
  ext a b
  by_cases hb : b = i
  · subst hb
    by_cases ha : a = b <;> simp [ha]
  · by_cases ha : a = b <;> simp [invAt_of_of_ne hb, ha, hb, Function.update_of_ne]

/-- `autToGL` of the Nielsen automorphism `g_a ↦ g_a g_b ^ n` is the transvection `1 + n E_{ba}`:
the `a`-th column becomes `e_a + n e_b`. -/
theorem autToGL_nielsenMul {a b : ι} (hab : a ≠ b) (n : ℤ) :
    autToGL (TauCeti.FreeGroup.nielsenMul a b hab n) = transvectionUnit hab.symm n := by
  ext i j
  rw [coe_autToGL, autMatrix_apply, coe_transvectionUnit_eq_one_add_single]
  by_cases hj : j = a
  · rw [hj, TauCeti.FreeGroup.nielsenMul_of_left]
    simp only [_root_.map_mul, _root_.map_zpow, expSum_of, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      Pi.add_apply, Pi.smul_apply, Pi.single_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    rcases eq_or_ne i b with rfl | hib
    · simp
    · simp [hib, hib.symm]
  · rw [TauCeti.FreeGroup.nielsenMul_of_ne a b j hab n hj]
    simp only [expSum_of, toAdd_ofAdd, Pi.single_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    grind

/-- **`B` is surjective.** -/
theorem autToGL_surjective : Function.Surjective (autToGL (ι := ι)) := by
  have hE : elementarySubgroup ι ℤ ≤ (autToGL (ι := ι)).range := by
    rw [elementarySubgroup_le_iff]
    intro i j hij c
    exact ⟨TauCeti.FreeGroup.nielsenMul j i hij.symm c, autToGL_nielsenMul hij.symm c⟩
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
    have hT : Matrix.GeneralLinearGroup.det (autToGL (invAt i)) = -1 := by
      simp [autToGL_invAt, Finset.prod_update_of_mem]
    obtain ⟨γ, hγ⟩ := hE (x := autToGL (invAt i) * M) (by simp [hT, h])
    refine ⟨invAt i * γ, ?_⟩
    rw [_root_.map_mul, hγ, ← mul_assoc, ← _root_.map_mul, invAt_mul_self, _root_.map_one, one_mul]

/-! ### The kernel `IA` and the outer automorphism group -/

/-- The kernel `IA_ι` of the abelianization representation: the automorphisms acting trivially
on the abelianization. -/
def IA (ι : Type*) [DecidableEq ι] [Fintype ι] : Subgroup (MulAut (FreeGroup ι)) :=
  (autToGL (ι := ι)).ker

instance : (IA ι).Normal :=
  MonoidHom.normal_ker _

/-- Inner automorphisms act trivially on the abelianization. -/
theorem conj_mem_IA (g : FreeGroup ι) : MulAut.conj g ∈ IA ι := by
  rw [IA, MonoidHom.mem_ker]
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

/-- The abelianization representation of the outer automorphism group,
`Out(F_ι) →* GL_ι(ℤ)`. -/
@[expose] def outerAutToGL : OuterAut (FreeGroup ι) →* GL ι ℤ :=
  QuotientGroup.lift _ autToGL <| by
    rintro _ ⟨g, rfl⟩
    exact conj_mem_IA g

@[simp]
theorem outerAutToGL_mk (γ : MulAut (FreeGroup ι)) :
    outerAutToGL (γ : OuterAut (FreeGroup ι)) = autToGL γ :=
  rfl

theorem outerAutToGL_surjective : Function.Surjective (outerAutToGL (ι := ι)) := by
  intro M
  obtain ⟨γ, rfl⟩ := autToGL_surjective M
  exact ⟨γ, rfl⟩

/-- The kernel of `Out(F_ι) →* GL_ι(ℤ)` is the image of `IA_ι`. -/
theorem ker_outerAutToGL : (outerAutToGL (ι := ι)).ker = (IA ι).map OuterAut.mk := by
  rw [outerAutToGL, QuotientGroup.ker_lift, IA]

end FreeGroup

/-! ### Groups with a free basis -/

namespace FreeGroupBasis

open FreeGroup

variable {ι G : Type*} [DecidableEq ι] [Fintype ι] [Group G]

/-- The abelianization representation `Aut(G) →* GL_ι(ℤ)` of a group with a free basis `b`. -/
@[expose] def autToGL (b : FreeGroupBasis ι G) : MulAut G →* GL ι ℤ :=
  FreeGroup.autToGL.comp (MulAut.congr b.repr).toMonoidHom

/-- The `(i, j)` entry of `b.autToGL γ` is the exponent sum of `g_i` in `b.repr (γ (b j))`. -/
theorem autToGL_apply (b : FreeGroupBasis ι G) (γ : MulAut G) (i j : ι) :
    (b.autToGL γ : Matrix ι ι ℤ) i j = (expSum (b.repr (γ (b j)))).toAdd i := by
  rfl

@[simp]
theorem autToGL_ofFreeGroup :
    (ofFreeGroup ι).autToGL = FreeGroup.autToGL (ι := ι) := by
  ext γ : 1
  simp [autToGL, ofFreeGroup]

/-- **Change of basis.** Moving the basis by an automorphism `δ` conjugates the representation by
`autToGL δ`. -/
theorem autToGL_map (b : FreeGroupBasis ι G) (δ γ : MulAut G) :
    (b.map δ).autToGL γ = (b.autToGL δ)⁻¹ * b.autToGL γ * b.autToGL δ := by
  rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul]
  rfl

end FreeGroupBasis
