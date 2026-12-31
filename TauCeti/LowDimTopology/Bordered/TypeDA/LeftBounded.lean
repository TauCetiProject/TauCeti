/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Hom
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity

/-!
# Left bounded type `DA` bimodules

Forgetting the right action of a type `DA` bimodule `P = ^B P_A` leaves a type `D` structure over
`B`: the operation `δ¹₁ : P → B ⊗ P` with no algebra input, whose structure equation is the
structure relation of `P` of length zero (`TauCeti.TypeDAStructure.toTypeD`). The bimodule is
**left bounded** (`TauCeti.TypeDAStructure.IsLeftBounded`) when this type `D` structure is bounded,
that is, when the iterates of `δ¹₁` vanish from some length on.

Lipshitz, Ozsváth and Thurston ask that, for each number `n` of algebra inputs, the iterated
operations `P ⊗ A^{⊗ n} → B^{⊗ k} ⊗ P` vanish for all large `k`. That follows from the case
`n = 0` taken as the definition here: at most `n` of the `k` operations have an input, so for `k`
large some long run of consecutive operations has none. This is
`TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_blockMatrix_eq_zero`, in
`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA`, where it makes the box tensor product `M ⊠ P`
finite for every type `A` module `M` over `B`, with no bound on the operations of `M`.

Left boundedness does not bound the number of inputs of the operations of `P`, and the vanishing
of the operations of `P` from some arity on does not make `P` left bounded.

## Main definitions

* `TauCeti.TypeDAStructure.toTypeD`: the type `D` structure underlying a type `DA` bimodule.
* `TauCeti.TypeDAStructure.IsLeftBounded`: left bounded type `DA` bimodules.

## Main results

* `TauCeti.TypeDAStructure.coeff_mem_morphisms`: the coefficient matrices of `P` are morphisms of
  the underlying type `D` structure.
* `TauCeti.TypeDAStructure.isLeftBounded_of_lt`: a bimodule whose operation `δ¹₁` strictly
  increases a height is left bounded.
* `TauCeti.TypeDAStructure.toTypeD_restrict`: the type `D` structure underlying a restriction.
* `TauCeti.TypeDAStructure.IsLeftBounded.restrict`: restrictions to generators closed under the
  operations are left bounded.
* `TauCeti.TypeDAStructure.isLeftBounded_identity`: the identity bimodule is left bounded.
* `TauCeti.TypeDAHom.isLeftBounded_cone_iff`: the mapping cone of a homomorphism is left bounded
  exactly when its source and target are; `TauCeti.TypeDAHom.isLeftBounded_cone_or` is the form for
  one-sided boundedness conditions.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (boundedness of bimodules) and §2.3 (box tensor products under one-sided boundedness).
-/

public section

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*} [Fintype Y]
  (P : TypeDAStructure dA dB ιB Y)

/-- The **type `D` structure underlying a type `DA` bimodule** `P = ^B P_A`: the generators and
idempotents of `P` with the operation `δ¹₁` with no algebra input. Its structure equation is the
structure relation of `P` of length zero. -/
def toTypeD : TypeDStructure dB ιB Y where
  idem := P.idem
  coeff := P.coeff 0 Fin.elim0
  idem_mul_coeff := P.idem_mul_coeff 0 _
  coeff_mul_idem := P.coeff_mul_idem 0 _
  map_coeff_add_coeff_mul_coeff := by
    have h := P.stasheff 0 Fin.elim0
    rw [ungradedStasheffMul_zero, ungradedStasheffDiff_def, Fin.sum_univ_zero, add_zero, add_zero,
      typeDAComp_def, Fin.sum_univ_one, add_comm] at h
    convert h using 3 <;> exact P.coeff_congr rfl fun l => l.elim0

@[simp]
theorem toTypeD_idem : P.toTypeD.idem = P.idem :=
  (rfl)

@[simp]
theorem toTypeD_coeff : P.toTypeD.coeff = P.coeff 0 Fin.elim0 :=
  (rfl)

/-- The coefficient matrices of a type `DA` bimodule are morphisms of its underlying type `D`
structure. -/
theorem coeff_mem_morphisms (n : ℕ) (a : Fin n → A) :
    P.coeff n a ∈ TypeDStructure.morphisms P.toTypeD P.toTypeD :=
  TypeDStructure.mem_morphisms_iff.mpr fun y y' => by
    rw [toTypeD_idem]
    exact ⟨P.idem_mul_coeff n a y y', P.coeff_mul_idem n a y y'⟩

/-- The type `D` structure underlying the restriction of `P` to generators closed under its
operations is the restriction of the one underlying `P`. -/
@[simp]
theorem toTypeD_restrict {p : Y → Prop} [DecidablePred p]
    (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) :
    (P.restrict p hp).toTypeD = P.toTypeD.restrict p fun y y' hy hy' => by
      rw [toTypeD_coeff]
      exact hp 0 _ y y' hy hy' := by
  refine TypeDStructure.ext (funext fun y => ?_) (Matrix.ext fun y y' => ?_)
  · rw [toTypeD_idem, restrict_idem, TypeDStructure.restrict_idem, toTypeD_idem]
  · rw [toTypeD_coeff, restrict_coeff, TypeDStructure.restrict_coeff, toTypeD_coeff]

variable [DecidableEq Y]

/-- A type `DA` bimodule is **left bounded** when its underlying type `D` structure is bounded:
the iterates of the operation `δ¹₁` with no algebra input vanish from some length on. -/
def IsLeftBounded : Prop :=
  P.toTypeD.IsBounded

theorem isLeftBounded_iff : P.IsLeftBounded ↔ P.toTypeD.IsBounded :=
  Iff.rfl

/-- A type `DA` bimodule whose operation `δ¹₁` strictly increases a height on the generators is
left bounded. -/
theorem isLeftBounded_of_lt (g : Y → ℕ) (hg : ∀ a y y', P.coeff 0 a y y' ≠ 0 → g y < g y') :
    P.IsLeftBounded :=
  P.toTypeD.isBounded_of_lt g fun y y' => hg _ y y'

variable {P} in
/-- The restriction of a left bounded type `DA` bimodule to generators closed under its operations
is left bounded. -/
theorem IsLeftBounded.restrict (hP : P.IsLeftBounded) {p : Y → Prop} [DecidablePred p]
    (hp : ∀ n a y y', p y → ¬p y' → P.coeff n a y y' = 0) : (P.restrict p hp).IsLeftBounded := by
  rw [isLeftBounded_iff, toTypeD_restrict]
  exact TypeDStructure.IsBounded.restrict hP _

/-- A type `DA` bimodule with `δ¹₁ = 0` is left bounded. -/
theorem isLeftBounded_of_coeff_zero_eq_zero (h : P.coeff 0 = 0) : P.IsLeftBounded :=
  P.isLeftBounded_of_lt 0 fun _ _ _ hne => absurd (by rw [h]; rfl) hne

/-- **The identity bimodule is left bounded**: its only operation has one algebra input. -/
theorem isLeftBounded_identity {d : A →ₗ[R] A} {ι : S → A} [Fintype S] [DecidableEq S] [CharP R 2]
    (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s)
    (hsum : ∑ s, ι s = 1) : (identity ι hd hι hιι hsum).IsLeftBounded :=
  isLeftBounded_of_coeff_zero_eq_zero _ (identity_coeff_eq_zero hd hι hιι hsum zero_ne_one)

end TypeDAStructure

namespace TypeDAHom

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y Y' : Type*} [Fintype Y]
  [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {P : TypeDAStructure dA dB ιB Y}
  {P' : TypeDAStructure dA dB ιB Y'}

/-- **The mapping cone of a homomorphism of type `DA` bimodules is left bounded exactly when the
source and the target are.** Its operation `δ¹₁` is block triangular, with the operations `δ¹₁` of
the source and the target on the diagonal, whatever the coefficients of the homomorphism. -/
@[simp]
theorem isLeftBounded_cone_iff (f : TypeDAHom P P') :
    f.cone.IsLeftBounded ↔ P.IsLeftBounded ∧ P'.IsLeftBounded := by
  -- The structure equation of `δ¹₁` of the mapping cone says that `f₀` is a cycle.
  have hf : TypeDStructure.morphismDifferential P.toTypeD P'.toTypeD (f.coeff 0 Fin.elim0) = 0 := by
    have h := f.cone.toTypeD.map_coeff_add_coeff_mul_coeff
    rw [TypeDAStructure.toTypeD_coeff, cone_coeff_apply, ← P.toTypeD_coeff, ← P'.toTypeD_coeff,
      TypeDStructure.map_fromBlocks_add_fromBlocks_mul_fromBlocks, ← Matrix.fromBlocks_zero,
      Matrix.fromBlocks_inj] at h
    exact h.2.1
  have h : f.cone.toTypeD = TypeDStructure.cone P.toTypeD P'.toTypeD (f.coeff 0 Fin.elim0)
      (TypeDStructure.mem_morphisms_iff.2 fun y y' =>
        ⟨f.idem_mul_coeff 0 _ y y', f.coeff_mul_idem 0 _ y y'⟩) hf :=
    TypeDStructure.ext (by simp) (by simp)
  rw [TypeDAStructure.isLeftBounded_iff, h, TypeDStructure.isBounded_cone_iff,
    TypeDAStructure.isLeftBounded_iff, TypeDAStructure.isLeftBounded_iff]

/-- **One-sided boundedness passes to mapping cones.** If each of the source and the target of a
homomorphism `f` is left bounded unless a condition `p` holds, then so is the mapping cone of `f`.
In a box tensor product with these bimodules as second factor, `p` says that the operations of the
first factor vanish from some arity on. -/
theorem isLeftBounded_cone_or {p : Prop} (f : TypeDAHom P P') (h : P.IsLeftBounded ∨ p)
    (h' : P'.IsLeftBounded ∨ p) : f.cone.IsLeftBounded ∨ p := by
  rw [isLeftBounded_cone_iff, and_or_right]
  exact ⟨h, h'⟩

end TypeDAHom

end TauCeti
