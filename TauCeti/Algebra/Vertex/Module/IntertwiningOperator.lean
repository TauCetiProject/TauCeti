/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Ordinary.Pullback
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.RingTheory.Binomial
import Mathlib.Tactic.FastInstance
import Mathlib.Tactic.Module

/-!
# Intertwining operators between modules of a vertex operator algebra

Let `M`, `N` and `P` be weak modules of a vertex operator algebra `V` over a field `K` of
characteristic zero. An *intertwining operator* of type `(P; M N)` is a formal series
`Y(x,z) y = ∑ᵣ x₍ᵣ₎ y z^(-r-1)`, bilinear in `x : M` and `y : N` with coefficients in `P`,
whose exponents `r` range over the whole scalar field `K`, subject to:

* truncation: for fixed `x`, `y` and `r`, the modes `x₍ᵣ₊ᵢ₎ y` vanish for large natural `i`;
* the derivative law `Y(L(-1)x,z) = ∂_z Y(x,z)`;
* the full Jacobi identity against every state of `V`.

For `K = ℂ` these are the intertwining operators of Frenkel, Huang and Lepowsky, without
logarithms. The exponents of a given operator are not required to lie in one coset of `ℤ`, and
truncation is not required to be uniform over cosets. Modules enter only through their weak
module structures, so the definition applies in particular to ordinary modules.

The definition, the commutator formula and the `L(0)` degree identity are adapted from
`FusionImpliesPivotal/ComplexIntertwiner.lean` in the Lean project `fusion-implies-pivotal`,
developed with Codex GPT-6.

The vacuum-coefficient section—mode vanishing, the morphism `vacuumModeHom`, and its
injectivity—follows Fedor K. Popov's Lean_VOA
[`VOA/Maintained/Intertwining/Huang/FusionUnit.lean`](https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Intertwining/Huang/FusionUnit.lean#L246-L310)
at revision 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1 (Apache 2.0), with the vacuum Jacobi
specialization replacing the source's annihilator-closure step.

The coefficient convention is that of `TauCeti.FormalVertexAxioms.WeakModule`: the mode indexed by
`r` is the coefficient of `z^(-r-1)`.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator`: intertwining operators, with
  their `K`-vector space structure.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.map` and `mapLinearMap`: transport
  by weak-module morphisms in both inputs and in the output, as a linear operation on
  intertwining operators.

* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.mapLinearEquiv`: transport by
  bijective weak-module morphisms, as a linear equivalence.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.pullback`, `pullbackLinearMap`
  and `pullbackEquiv`: restriction along a morphism of vertex operator algebras preserving the
  conformal vectors, a linear map that is a linear equivalence when the morphism is surjective.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.congr`: transport along a surjective
  conformal morphism of vertex operator algebras, such as an isomorphism, together with
  isomorphisms of the modules with the restricted ones.
* `TauCeti.FormalVertexAxioms.WeakModule.toIntertwiningOperator`: a weak module field
  as an intertwining operator of type `(M; V M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.vacuumModeEquiv`: the linear
  equivalence `I(V, M; N) ≃ Hom(M, N)` given by the vacuum coefficient.

## Main results

* `VertexOperator.hasFiniteSupport_intertwining_jacobi_lhs` and
  `VertexOperator.hasFiniteSupport_intertwining_jacobi_rhs`: both sums in the Jacobi identity are
  finite, for any family of modes with the needed truncation.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.ncoeff_field_mode_sub_eq_finsum`:
  the commutator formula.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.L_neg_one_mode` and
  `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.L_zero_mode`: the brackets with
  `L(-1)` and `L(0)`.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.mode_mem_weightSpace`: if `x` and
  `y` have weights `α` and `β`, then `x₍ᵣ₎ y` has weight `α + β - r - 1`.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.vacuumModeHom`:
  extraction of the vacuum coefficient as a module morphism, which determines an
  adjoint-input intertwining operator.
* `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.mode_intCast_apply` and
  `TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator.mode_eq_zero_of_not_exists_intCast`:
  an intertwining operator of type `(N; V M)` is `Y_n(a, y) = Y_{-1}(1, a_n y)` at integral
  indices and vanishes at nonintegral ones.

## References

* I. Frenkel, Y.-Z. Huang, J. Lepowsky, *On axiomatic approaches to vertex operator algebras
  and modules*, Section 5.4.
* F. K. Popov, `FusionUnit.lean` in Lean_VOA, revision
  72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-/

public section

noncomputable section

open scoped VertexOperator

/-! ### Finiteness of the Jacobi sums -/

namespace VertexOperator

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- For a field `F` on `M` and any family `Y` of bilinear modes, the sum over iterated modes in the
Jacobi identity is finite. -/
theorem hasFiniteSupport_intertwining_jacobi_lhs (F : VertexOperator R M)
    (Y : R → M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) (m n : ℤ) (r : R) :
    Function.HasFiniteSupport (fun i : ℕ ↦
      Ring.choose m i • Y (m + r - i) ((F[[n + i]]) x) y) := by
  obtain ⟨d, hd⟩ := F.exists_forall_ncoeff_add_apply_eq_zero x n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero d fun i hi ↦ by simp [hd i hi]

/-- For fields `F` on `N` and `G` on `P`, and a family `Y` of bilinear modes that is truncated at
the inputs `x`, `y` along the natural translates of `r`, the sum over composed modes in the Jacobi
identity is finite. -/
theorem hasFiniteSupport_intertwining_jacobi_rhs (F : VertexOperator R N) (G : VertexOperator R P)
    (Y : R → M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) (m n : ℤ) (r : R)
    (hY : ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y (r + i) x y = 0) :
    Function.HasFiniteSupport (fun i : ℕ ↦ ((-1 : ℤ) ^ i * Ring.choose n i) •
      ((G[[m + n - i]]) (Y (r + i) x y) -
        (n.negOnePow : ℤ) • Y (n + r - i) x ((F[[m + i]]) y))) := by
  obtain ⟨d, hd⟩ := hY
  obtain ⟨e, he⟩ := F.exists_forall_ncoeff_add_apply_eq_zero y m
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero (max d e) fun i hi ↦ by
    simp [hd i (le_of_max_le_left hi), he i (le_of_max_le_right hi)]

end VertexOperator

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N P : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
  {A : VertexOperatorAlgebraAxioms K V}

/-- An intertwining operator of type `(P; M N)` between weak modules of a vertex operator
algebra: a family of bilinear modes `x₍ᵣ₎ y`, the coefficients of `z^(-r-1)`, indexed by the
scalar field and satisfying truncation along integer translates, the `L(-1)`-derivative law and
the full Jacobi identity. -/
@[ext]
structure IntertwiningOperator (B : A.WeakModule M) (C : A.WeakModule N)
    (D : A.WeakModule P) where
  /-- The mode `x₍ᵣ₎ y`, the coefficient of `z^(-r-1)`. -/
  mode : K → M →ₗ[K] N →ₗ[K] P
  /-- For fixed inputs, the modes vanish far enough along the natural translates of an index. -/
  exists_forall_mode_add_eq_zero : ∀ (x : M) (y : N) (r : K),
    ∃ d : ℕ, ∀ i : ℕ, d ≤ i → mode (r + i) x y = 0
  /-- The derivative law `(L(-1)x)₍ᵣ₎ = -r x₍ᵣ₋₁₎`. -/
  mode_L_neg_one : ∀ (r : K) (x : M) (y : N),
    mode r (B.L (-1) x) y = (-r) • mode (r - 1) x y
  /-- The full Jacobi identity, in the normalization of `WeakModule.jacobi`. -/
  jacobi : ∀ (a : V) (x : M) (y : N) (m n : ℤ) (r : K),
    (∑ᶠ i : ℕ, Ring.choose m i • mode (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) (mode (r + i) x y) -
          (n.negOnePow : ℤ) • mode (n + r - i) x (((C.field a)[[m + i]]) y))

namespace IntertwiningOperator

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- An intertwining operator is determined by its modes. -/
theorem mode_injective :
    Function.Injective (mode : IntertwiningOperator B C D → K → M →ₗ[K] N →ₗ[K] P) :=
  fun _ _ ↦ IntertwiningOperator.ext

/-! ### The vector space of intertwining operators -/

/-- The Jacobi identity is preserved by sums. -/
private theorem jacobi_add (I J : IntertwiningOperator B C D) (a : V) (x : M) (y : N)
    (m n : ℤ) (r : K) :
    (∑ᶠ i : ℕ, Ring.choose m i • (I.mode + J.mode) (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) ((I.mode + J.mode) (r + i) x y) -
          (n.negOnePow : ℤ) • (I.mode + J.mode) (n + r - i) x (((C.field a)[[m + i]]) y)) := by
  have h := congrArg₂ (· + ·) (I.jacobi a x y m n r) (J.jacobi a x y m n r)
  rw [← finsum_add_distrib ((B.field a).hasFiniteSupport_intertwining_jacobi_lhs I.mode x y m n r)
      ((B.field a).hasFiniteSupport_intertwining_jacobi_lhs J.mode x y m n r),
    ← finsum_add_distrib
      ((C.field a).hasFiniteSupport_intertwining_jacobi_rhs (D.field a) I.mode x y m n r
        (I.exists_forall_mode_add_eq_zero x y r))
      ((C.field a).hasFiniteSupport_intertwining_jacobi_rhs (D.field a) J.mode x y m n r
        (J.exists_forall_mode_add_eq_zero x y r))] at h
  convert h using 3 with i i
  · simp
  · simp only [Pi.add_apply, LinearMap.add_apply, map_add, ← smul_add]
    congr 1
    rw [smul_add]
    abel

/-- The Jacobi identity is preserved by scalar multiples. -/
private theorem jacobi_smul (c : K) (I : IntertwiningOperator B C D) (a : V) (x : M) (y : N)
    (m n : ℤ) (r : K) :
    (∑ᶠ i : ℕ, Ring.choose m i • (c • I.mode) (m + r - i) (((B.field a)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) ((c • I.mode) (r + i) x y) -
          (n.negOnePow : ℤ) • (c • I.mode) (n + r - i) x (((C.field a)[[m + i]]) y)) := by
  have h := congrArg (c • ·) (I.jacobi a x y m n r)
  simp only [smul_finsum] at h
  convert h using 3 with i i
  · simp [smul_comm c]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul]
    rw [smul_comm (n.negOnePow : ℤ) c, ← smul_sub, smul_comm c]

variable (B C D) in
/-- The mode families of intertwining operators form a subspace of all families of bilinear
maps. -/
def modeSubmodule : Submodule K (K → M →ₗ[K] N →ₗ[K] P) where
  carrier := Set.range (mode : IntertwiningOperator B C D → _)
  zero_mem' := ⟨{ mode := 0
                  exists_forall_mode_add_eq_zero := by simp
                  mode_L_neg_one := by simp
                  jacobi := by simp }, rfl⟩
  add_mem' := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    refine ⟨{ mode := I.mode + J.mode
              exists_forall_mode_add_eq_zero := fun x y r ↦ ?_
              mode_L_neg_one := fun r x y ↦ ?_
              jacobi := jacobi_add I J }, rfl⟩
    · obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero x y r
      obtain ⟨e, he⟩ := J.exists_forall_mode_add_eq_zero x y r
      exact ⟨max d e, fun i hi ↦ by
        simp [hd i (le_of_max_le_left hi), he i (le_of_max_le_right hi)]⟩
    · simp [I.mode_L_neg_one, J.mode_L_neg_one]
  smul_mem' := by
    rintro c _ ⟨I, rfl⟩
    refine ⟨{ mode := c • I.mode
              exists_forall_mode_add_eq_zero := fun x y r ↦ ?_
              mode_L_neg_one := fun r x y ↦ ?_
              jacobi := jacobi_smul c I }, rfl⟩
    · obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero x y r
      exact ⟨d, fun i hi ↦ by simp [hd i hi]⟩
    · simp [I.mode_L_neg_one, smul_comm c]

/-- A family of bilinear maps lies in `modeSubmodule` exactly when it is the mode family of an
intertwining operator. -/
@[simp]
theorem mem_modeSubmodule_iff {Y : K → M →ₗ[K] N →ₗ[K] P} :
    Y ∈ modeSubmodule B C D ↔ ∃ I : IntertwiningOperator B C D, I.mode = Y := Iff.rfl

variable (B C D) in
/-- Intertwining operators are the elements of the subspace of their mode families. -/
def equivModeSubmodule : IntertwiningOperator B C D ≃ modeSubmodule B C D :=
  Equiv.ofInjective mode mode_injective

/-- The element of `modeSubmodule` given by an intertwining operator is its mode family. -/
@[simp]
theorem coe_equivModeSubmodule_apply (I : IntertwiningOperator B C D) :
    (equivModeSubmodule B C D I : K → M →ₗ[K] N →ₗ[K] P) = I.mode := (rfl)

/-- The intertwining operator given by an element of `modeSubmodule` has that element as its mode
family. -/
@[simp]
theorem mode_equivModeSubmodule_symm_apply (Y : modeSubmodule B C D) :
    ((equivModeSubmodule B C D).symm Y).mode = Y :=
  congrArg Subtype.val ((equivModeSubmodule B C D).apply_symm_apply Y)

/-- Intertwining operators are added mode by mode. -/
instance : AddCommGroup (IntertwiningOperator B C D) :=
  fast_instance% (equivModeSubmodule B C D).addCommGroup

/-- Scalars act on intertwining operators mode by mode. -/
instance : Module K (IntertwiningOperator B C D) :=
  fast_instance% (equivModeSubmodule B C D).addEquiv.module K

variable (B C D) in
/-- The mode family of an intertwining operator, as a linear map. -/
def modeLinearMap : IntertwiningOperator B C D →ₗ[K] K → M →ₗ[K] N →ₗ[K] P :=
  (modeSubmodule B C D).subtype ∘ₗ ((equivModeSubmodule B C D).addEquiv.linearEquiv K).toLinearMap

/-- `modeLinearMap` is the mode family. -/
@[simp]
theorem modeLinearMap_apply (I : IntertwiningOperator B C D) :
    modeLinearMap B C D I = I.mode := (rfl)

/-- The modes of the zero operator vanish. -/
@[simp]
theorem mode_zero : (0 : IntertwiningOperator B C D).mode = 0 := map_zero (modeLinearMap B C D)

/-- The modes of a sum are the sums of the modes. -/
@[simp]
theorem mode_add (I J : IntertwiningOperator B C D) : (I + J).mode = I.mode + J.mode :=
  map_add (modeLinearMap B C D) I J

/-- The modes of a negative are the negatives of the modes. -/
@[simp]
theorem mode_neg (I : IntertwiningOperator B C D) : (-I).mode = -I.mode :=
  map_neg (modeLinearMap B C D) I

/-- The modes of a difference are the differences of the modes. -/
@[simp]
theorem mode_sub (I J : IntertwiningOperator B C D) : (I - J).mode = I.mode - J.mode :=
  map_sub (modeLinearMap B C D) I J

/-- The modes of a scalar multiple are the scalar multiples of the modes. -/
@[simp]
theorem mode_smul (c : K) (I : IntertwiningOperator B C D) : (c • I).mode = c • I.mode :=
  map_smul (modeLinearMap B C D) c I

/-! ### Transport along module morphisms -/

section Map

variable {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

/-- Precompose in both inputs and postcompose in the output along weak-module morphisms.
The construction follows the first-input and output composition proofs in Fedor K. Popov's
Lean_VOA, `VOA/Maintained/Intertwining/Huang/FusionUnit.lean` at
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. -/
def map (I : IntertwiningOperator B C D) (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    IntertwiningOperator B' C' D' where
  mode r := ((I.mode r).compl₁₂ f.toLinearMap g.toLinearMap).compr₂ h.toLinearMap
  exists_forall_mode_add_eq_zero x y r := by
    obtain ⟨d, hd⟩ := I.exists_forall_mode_add_eq_zero (f x) (g y) r
    exact ⟨d, fun i hi ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Hom.coe_toLinearMap,
        hd i hi, map_zero]⟩
  mode_L_neg_one r x y := by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Hom.coe_toLinearMap,
      Hom.map_L_apply, I.mode_L_neg_one, map_smul]
  jacobi a x y m n r := by
    have lhs := (B.field a).hasFiniteSupport_intertwining_jacobi_lhs I.mode (f x) (g y) m n r
    have rhs := (C.field a).hasFiniteSupport_intertwining_jacobi_rhs (D.field a) I.mode
      (f x) (g y) m n r (I.exists_forall_mode_add_eq_zero (f x) (g y) r)
    have eq := congrArg (fun z ↦ h z) (I.jacobi a (f x) (g y) m n r)
    rw [map_finsum h lhs, map_finsum h rhs] at eq
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Hom.coe_toLinearMap,
      Hom.map_ncoeff_field_apply, Function.comp_apply, map_zsmul, map_sub] using eq

/-- Transport acts on each mode by applying the two input maps and then the output map. -/
@[simp]
theorem mode_map_apply (I : IntertwiningOperator B C D)
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D') (r : K) (x : M') (y : N') :
    (I.map f g h).mode r x y = h (I.mode r (f x) (g y)) := (rfl)

/-- Transport along fixed module morphisms is linear in the intertwining operator. -/
def mapLinearMap (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    IntertwiningOperator B C D →ₗ[K] IntertwiningOperator B' C' D' where
  toFun I := I.map f g h
  map_add' I J := by
    apply mode_injective
    exact funext fun r ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp
  map_smul' c I := by
    apply mode_injective
    exact funext fun r ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp

/-- The linear transport map acts by `IntertwiningOperator.map`. -/
@[simp]
theorem mapLinearMap_apply (f : Hom B' B) (g : Hom C' C) (h : Hom D D')
    (I : IntertwiningOperator B C D) : mapLinearMap f g h I = I.map f g h := (rfl)

/-- Transport preserves zero. -/
@[simp]
protected theorem map_zero (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    (0 : IntertwiningOperator B C D).map f g h = 0 :=
  (mapLinearMap f g h).map_zero

/-- Transport preserves addition. -/
@[simp]
protected theorem map_add (I J : IntertwiningOperator B C D)
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    (I + J).map f g h = I.map f g h + J.map f g h :=
  (mapLinearMap f g h).map_add I J

/-- Transport preserves negation. -/
@[simp]
protected theorem map_neg (I : IntertwiningOperator B C D)
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    (-I).map f g h = -(I.map f g h) :=
  (mapLinearMap f g h).map_neg I

/-- Transport preserves subtraction. -/
@[simp]
protected theorem map_sub (I J : IntertwiningOperator B C D)
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    (I - J).map f g h = I.map f g h - J.map f g h :=
  (mapLinearMap f g h).map_sub I J

/-- Transport preserves scalar multiplication. -/
@[simp]
protected theorem map_smul (c : K) (I : IntertwiningOperator B C D)
    (f : Hom B' B) (g : Hom C' C) (h : Hom D D') :
    (c • I).map f g h = c • I.map f g h :=
  (mapLinearMap f g h).map_smul c I

/-- Transport along three identity morphisms fixes the intertwining operator. -/
@[simp]
theorem map_id (I : IntertwiningOperator B C D) :
    I.map (Hom.id B) (Hom.id C) (Hom.id D) = I := by
  apply mode_injective
  exact funext fun r ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp

variable {M'' N'' P'' : Type*} [AddCommGroup M''] [Module K M'']
  [AddCommGroup N''] [Module K N''] [AddCommGroup P''] [Module K P'']
  {B'' : A.WeakModule M''} {C'' : A.WeakModule N''} {D'' : A.WeakModule P''}

/-- Successive transports compose contravariantly in the inputs and covariantly in the output. -/
@[simp]
theorem map_map (I : IntertwiningOperator B C D) (f : Hom B' B) (g : Hom C' C)
    (h : Hom D D') (f' : Hom B'' B') (g' : Hom C'' C') (h' : Hom D' D'') :
    (I.map f g h).map f' g' h' = I.map (f.comp f') (g.comp g') (h'.comp h) := by
  apply mode_injective
  exact funext fun r ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
    by simp only [mode_map_apply, Hom.comp_apply]

end Map

/-! ### Transport along isomorphisms of weak modules -/

section MapEquiv

variable {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

/-- Bijective weak-module morphisms `f : B → B'`, `g : C → C'` and `h : D → D'` identify the
intertwining operators of types `(D; B C)` and `(D'; B' C')`, by
`Y_r(x, y) ↦ h (Y_r(f⁻¹ x, g⁻¹ y))`. -/
def mapLinearEquiv (f : Hom B B') (hf : Function.Bijective f) (g : Hom C C')
    (hg : Function.Bijective g) (h : Hom D D') (hh : Function.Bijective h) :
    IntertwiningOperator B C D ≃ₗ[K] IntertwiningOperator B' C' D' where
  __ := mapLinearMap (f.symmOfBijective hf) (g.symmOfBijective hg) h
  invFun J := J.map f g (h.symmOfBijective hh)
  left_inv I := by simp
  right_inv J := by simp

/-- The forward transport precomposes with the inverse input isomorphisms and postcomposes with
the output isomorphism. -/
@[simp]
theorem mapLinearEquiv_apply (f : Hom B B') (hf : Function.Bijective f) (g : Hom C C')
    (hg : Function.Bijective g) (h : Hom D D') (hh : Function.Bijective h)
    (I : IntertwiningOperator B C D) :
    mapLinearEquiv f hf g hg h hh I = I.map (f.symmOfBijective hf) (g.symmOfBijective hg) h :=
  (rfl)

/-- The inverse transport precomposes with the input isomorphisms and postcomposes with the
inverse output isomorphism. -/
@[simp]
theorem mapLinearEquiv_symm_apply (f : Hom B B') (hf : Function.Bijective f) (g : Hom C C')
    (hg : Function.Bijective g) (h : Hom D D') (hh : Function.Bijective h)
    (J : IntertwiningOperator B' C' D') :
    (mapLinearEquiv f hf g hg h hh).symm J = J.map f g (h.symmOfBijective hh) := (rfl)

/-- Transport along identity morphisms is the identity. -/
@[simp]
theorem mapLinearEquiv_id :
    mapLinearEquiv (Hom.id B) (by simpa using Function.bijective_id) (Hom.id C)
      (by simpa using Function.bijective_id) (Hom.id D) (by simpa using Function.bijective_id) =
      LinearEquiv.refl K _ := by
  ext I r x y
  simp

variable {M'' N'' P'' : Type*} [AddCommGroup M''] [Module K M'']
  [AddCommGroup N''] [Module K N''] [AddCommGroup P''] [Module K P'']
  {B'' : A.WeakModule M''} {C'' : A.WeakModule N''} {D'' : A.WeakModule P''}

/-- Successive transports along isomorphisms are transport along the composite isomorphisms. -/
theorem mapLinearEquiv_trans (f : Hom B B') (hf : Function.Bijective f) (g : Hom C C')
    (hg : Function.Bijective g) (h : Hom D D') (hh : Function.Bijective h)
    (f' : Hom B' B'') (hf' : Function.Bijective f') (g' : Hom C' C'')
    (hg' : Function.Bijective g') (h' : Hom D' D'') (hh' : Function.Bijective h') :
    (mapLinearEquiv f hf g hg h hh).trans (mapLinearEquiv f' hf' g' hg' h' hh') =
      mapLinearEquiv (f'.comp f) (by simpa using hf'.comp hf) (g'.comp g)
        (by simpa using hg'.comp hg) (h'.comp h) (by simpa using hh'.comp hh) := by
  ext I : 1
  rw [LinearEquiv.trans_apply, mapLinearEquiv_apply, mapLinearEquiv_apply, mapLinearEquiv_apply,
    map_map, Hom.symmOfBijective_comp_symmOfBijective f' hf' f hf,
    Hom.symmOfBijective_comp_symmOfBijective g' hg' g hg]

end MapEquiv

/-! ### Restriction along conformal morphisms of vertex operator algebras

A morphism `f : V → W` of the underlying vertex algebras that carries the conformal vector of `V`
to that of `W` restricts weak `W`-modules to weak `V`-modules with the same `L(-1)`. An
intertwining operator among weak `W`-modules is then one among their restrictions, with the same
modes. When `f` is surjective, every intertwining operator among the restrictions arises in this
way. -/

section Pullback

variable {W : Type*} [AddCommGroup W] [Module K W] {A' : VertexOperatorAlgebraAxioms K W}
  {B : A'.WeakModule M} {C : A'.WeakModule N} {D : A'.WeakModule P}

/-- Restrict an intertwining operator among weak `W`-modules along a morphism `f : V → W`
preserving the conformal vectors. The modes are unchanged. -/
def pullback (I : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f) where
  mode := I.mode
  exists_forall_mode_add_eq_zero := I.exists_forall_mode_add_eq_zero
  mode_L_neg_one r x y := by
    rw [B.L_pullback hf]
    exact I.mode_L_neg_one r x y
  jacobi a x y m n r := by
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using I.jacobi (f a) x y m n r

/-- Restriction leaves the modes unchanged. -/
@[simp]
theorem mode_pullback (I : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) : (I.pullback f hf).mode = I.mode := (rfl)

/-- Restriction along a morphism preserving the conformal vectors is linear in the intertwining
operator. -/
def pullbackLinearMap (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    IntertwiningOperator B C D →ₗ[K]
      IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f) where
  toFun I := I.pullback f hf
  map_add' _ _ := mode_injective (by simp)
  map_smul' _ _ := mode_injective (by simp)

/-- The linear restriction map acts by `IntertwiningOperator.pullback`. -/
@[simp]
theorem pullbackLinearMap_apply (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (I : IntertwiningOperator B C D) :
    pullbackLinearMap f hf I = I.pullback f hf := (rfl)

/-- Restriction preserves zero. -/
@[simp]
theorem pullback_zero (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    (0 : IntertwiningOperator B C D).pullback f hf = 0 :=
  (pullbackLinearMap f hf).map_zero

/-- Restriction preserves addition. -/
@[simp]
theorem pullback_add (I J : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    (I + J).pullback f hf = I.pullback f hf + J.pullback f hf :=
  (pullbackLinearMap f hf).map_add I J

/-- Restriction preserves negation. -/
@[simp]
theorem pullback_neg (I : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    (-I).pullback f hf = -(I.pullback f hf) :=
  (pullbackLinearMap f hf).map_neg I

/-- Restriction preserves subtraction. -/
@[simp]
theorem pullback_sub (I J : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) :
    (I - J).pullback f hf = I.pullback f hf - J.pullback f hf :=
  (pullbackLinearMap f hf).map_sub I J

/-- Restriction preserves scalar multiplication. -/
@[simp]
theorem pullback_smul (c : K) (I : IntertwiningOperator B C D)
    (f : A.Hom A'.toFormalVertexAxioms) (hf : f A.conformalVector = A'.conformalVector) :
    (c • I).pullback f hf = c • I.pullback f hf :=
  (pullbackLinearMap f hf).map_smul c I

/-- Recover an intertwining operator among weak `W`-modules from one among their restrictions
along a surjective morphism `f : V → W` preserving the conformal vectors. The modes are
unchanged. -/
def ofPullback (f : A.Hom A'.toFormalVertexAxioms) (hf : f A.conformalVector = A'.conformalVector)
    (hsurj : Function.Surjective f)
    (I : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    IntertwiningOperator B C D where
  mode := I.mode
  exists_forall_mode_add_eq_zero := I.exists_forall_mode_add_eq_zero
  mode_L_neg_one r x y := by
    rw [← B.L_pullback hf]
    exact I.mode_L_neg_one r x y
  jacobi a x y m n r := by
    obtain ⟨b, rfl⟩ := hsurj a
    simpa only [pullback_field, LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap]
      using I.jacobi b x y m n r

/-- Recovery leaves the modes unchanged. -/
@[simp]
theorem mode_ofPullback (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (I : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    (ofPullback f hf hsurj I).mode = I.mode := (rfl)

/-- Recovery undoes restriction. -/
@[simp]
theorem ofPullback_pullback (I : IntertwiningOperator B C D) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f) :
    ofPullback f hf hsurj (I.pullback f hf) = I := (rfl)

/-- Restriction undoes recovery. -/
@[simp]
theorem pullback_ofPullback (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (I : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    (ofPullback f hf hsurj I).pullback f hf = I := (rfl)

/-- Restriction commutes with transport along weak-module morphisms. -/
@[simp]
theorem pullback_map {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
    {B' : A'.WeakModule M'} {C' : A'.WeakModule N'} {D' : A'.WeakModule P'}
    (I : IntertwiningOperator B C D) (g : Hom B' B) (g' : Hom C' C) (g'' : Hom D D')
    (f : A.Hom A'.toFormalVertexAxioms) (hf : f A.conformalVector = A'.conformalVector) :
    (I.map g g' g'').pullback f hf =
      (I.pullback f hf).map (g.pullback f) (g'.pullback f) (g''.pullback f) :=
  mode_injective (funext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp)

/-- Restriction along a surjective morphism preserving the conformal vectors is a linear
equivalence of spaces of intertwining operators. -/
def pullbackEquiv (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f) :
    IntertwiningOperator B C D ≃ₗ[K]
      IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f) where
  __ := pullbackLinearMap f hf
  invFun I := ofPullback f hf hsurj I
  left_inv _ := (rfl)
  right_inv _ := (rfl)

/-- The forward equivalence restricts along `f`. -/
@[simp]
theorem pullbackEquiv_apply (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (I : IntertwiningOperator B C D) : pullbackEquiv f hf hsurj I = I.pullback f hf := (rfl)

/-- The inverse equivalence recovers the intertwining operator among weak `W`-modules. -/
@[simp]
theorem pullbackEquiv_symm_apply (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (I : IntertwiningOperator (B.pullback f) (C.pullback f) (D.pullback f)) :
    (pullbackEquiv f hf hsurj).symm I = ofPullback f hf hsurj I := (rfl)

/-! ### Transport along isomorphisms of vertex operator algebras -/

variable {M' N' P' : Type*} [AddCommGroup M'] [Module K M']
  [AddCommGroup N'] [Module K N'] [AddCommGroup P'] [Module K P']
  {E : A.WeakModule M'} {F : A.WeakModule N'} {G : A.WeakModule P'}

/-- **Transport of intertwining operators.** Let `f : V → W` be a surjective morphism of vertex
operator algebras preserving the conformal vectors, for instance an isomorphism, and let
`e_E : E ≅ f^* B`, `e_F : F ≅ f^* C` and `e_G : G ≅ f^* D` be bijective morphisms of weak
`V`-modules. Then the intertwining operators of type `(G; E F)` and of type `(D; B C)` correspond
by `Y_r(x, y) ↦ e_G (Y_r(e_E⁻¹ x, e_F⁻¹ y))`. -/
def congr (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (eE : Hom E (B.pullback f)) (hE : Function.Bijective eE)
    (eF : Hom F (C.pullback f)) (hF : Function.Bijective eF)
    (eG : Hom G (D.pullback f)) (hG : Function.Bijective eG) :
    IntertwiningOperator E F G ≃ₗ[K] IntertwiningOperator B C D :=
  (mapLinearEquiv eE hE eF hF eG hG).trans (pullbackEquiv f hf hsurj).symm

/-- The modes of a transported intertwining operator are
`Y_r(x, y) ↦ e_G (Y_r(e_E⁻¹ x, e_F⁻¹ y))`. -/
@[simp]
theorem mode_congr_apply (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (eE : Hom E (B.pullback f)) (hE : Function.Bijective eE)
    (eF : Hom F (C.pullback f)) (hF : Function.Bijective eF)
    (eG : Hom G (D.pullback f)) (hG : Function.Bijective eG)
    (Y : IntertwiningOperator E F G) (r : K) (x : M) (y : N) :
    (congr f hf hsurj eE hE eF hF eG hG Y).mode r x y =
      eG (Y.mode r (eE.symmOfBijective hE x) (eF.symmOfBijective hF y)) := (rfl)

/-- The modes of an intertwining operator transported back are
`Y_r(x, y) ↦ e_G⁻¹ (Y_r(e_E x, e_F y))`. -/
@[simp]
theorem mode_congr_symm_apply (f : A.Hom A'.toFormalVertexAxioms)
    (hf : f A.conformalVector = A'.conformalVector) (hsurj : Function.Surjective f)
    (eE : Hom E (B.pullback f)) (hE : Function.Bijective eE)
    (eF : Hom F (C.pullback f)) (hF : Function.Bijective eF)
    (eG : Hom G (D.pullback f)) (hG : Function.Bijective eG)
    (Y : IntertwiningOperator B C D) (r : K) (x : M') (y : N') :
    ((congr f hf hsurj eE hE eF hF eG hG).symm Y).mode r x y =
      eG.symmOfBijective hG (Y.mode r (eE x) (eF y)) := (rfl)

end Pullback

/-! ### The commutator formula and the conformal brackets -/

variable (I : IntertwiningOperator B C D)

/-- The commutator formula: `a₍ₘ₎ (x₍ᵣ₎ y) - x₍ᵣ₎ (a₍ₘ₎ y) = ∑ᵢ (m choose i) (a₍ᵢ₎ x)₍ₘ₊ᵣ₋ᵢ₎ y`. -/
theorem ncoeff_field_mode_sub_eq_finsum (a : V) (x : M) (y : N) (m : ℤ) (r : K) :
    ((D.field a)[[m]]) (I.mode r x y) - I.mode r x (((C.field a)[[m]]) y) =
      ∑ᶠ i : ℕ, Ring.choose m i • I.mode (m + r - i) (((B.field a)[[(i : ℤ)]]) x) y := by
  have h := I.jacobi a x y m 0 r
  conv_rhs at h =>
    rw [TauCeti.Ring.finsum_choose_zero_mul_smul]
  simpa using h.symm

/-- The iterate formula obtained by specializing the first Jacobi index to zero. -/
theorem mode_ncoeff_field_eq_finsum (a : V) (x : M) (y : N) (n : ℤ) (r : K) :
    I.mode r (((B.field a)[[n]]) x) y =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[n - i]]) (I.mode (r + i) x y) -
          (n.negOnePow : ℤ) • I.mode (n + r - i) x (((C.field a)[[(i : ℤ)]]) y)) := by
  have h := I.jacobi a x y 0 n r
  rw [TauCeti.Ring.finsum_choose_zero_smul] at h
  simpa using h

/-- The bracket of `L(-1)` with a mode: `L(-1) (x₍ᵣ₎ y) = x₍ᵣ₎ (L(-1) y) - r x₍ᵣ₋₁₎ y`. -/
theorem L_neg_one_mode (r : K) (x : M) (y : N) :
    D.L (-1) (I.mode r x y) = I.mode r x (C.L (-1) y) - r • I.mode (r - 1) x y := by
  have h := I.ncoeff_field_mode_sub_eq_finsum A.conformalVector x y 0 r
  rw [TauCeti.Ring.finsum_choose_zero_smul] at h
  have hx := I.mode_L_neg_one r x y
  simp only [L_def, neg_add_cancel] at hx ⊢
  simp only [Int.cast_zero, zero_add, Nat.cast_zero, sub_zero, hx] at h
  rw [sub_eq_iff_eq_add.mp h, neg_smul]
  abel

/-- The bracket of `L(0)` with a mode:
`L(0) (x₍ᵣ₎ y) = (L(0) x)₍ᵣ₎ y + x₍ᵣ₎ (L(0) y) - (r + 1) x₍ᵣ₎ y`. -/
theorem L_zero_mode (r : K) (x : M) (y : N) :
    D.L 0 (I.mode r x y) =
      I.mode r (B.L 0 x) y + I.mode r x (C.L 0 y) - (r + 1) • I.mode r x y := by
  have h := I.ncoeff_field_mode_sub_eq_finsum A.conformalVector x y 1 r
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 2) (fun i hi ↦ by
    simp [TauCeti.Ring.choose_one_of_two_le ℤ hi])] at h
  have hx := I.mode_L_neg_one (1 + r) x y
  simp only [L_def, neg_add_cancel, zero_add, add_sub_cancel_left] at hx ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
    Ring.choose_one_right, one_smul, zero_add, Int.cast_one, Nat.cast_zero, Nat.cast_one,
    sub_zero, add_sub_cancel_left, hx] at h
  rw [sub_eq_iff_eq_add.mp h, neg_smul, add_comm 1 r]
  abel

/-- Modes are homogeneous: if `x` has weight `α` and `y` has weight `β`, then `x₍ᵣ₎ y` has weight
`α + β - r - 1`. -/
theorem mode_mem_weightSpace {α β : K} {x : M} {y : N} (hx : x ∈ B.weightSpace α)
    (hy : y ∈ C.weightSpace β) (r : K) : I.mode r x y ∈ D.weightSpace (α + β - r - 1) := by
  rw [mem_weightSpace_iff] at hx hy ⊢
  rw [L_zero_mode, hx, hy]
  simp only [map_smul, LinearMap.smul_apply]
  module

/-! ### The vacuum coefficient of an adjoint-input intertwining operator -/

section Vacuum

variable [HasUniqueDiv V]
variable (Y : IntertwiningOperator A.adjointWeakModule C D)

/-- For an adjoint-input intertwining operator, every mode of the vacuum with index other than −1
vanishes. -/
@[simp]
theorem mode_vacuum_eq_zero_of_ne {r : K} (hr : r ≠ -1) : Y.mode r A.vacuum = 0 := by
  ext y
  have h := Y.mode_L_neg_one (r + 1) A.vacuum y
  simp only [A.L_adjointWeakModule, A.L_neg_one_eq_translation, A.translation_vacuum,
    map_zero, LinearMap.zero_apply, add_sub_cancel_right] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (neg_ne_zero.mpr (fun e ↦ hr (eq_neg_of_add_eq_zero_left e)))

/-- The vacuum coefficient at index −1 of an adjoint-input intertwining operator is a
weak-module morphism. -/
def vacuumModeHom : Hom C D where
  toLinearMap := Y.mode (-1) A.vacuum
  map_ncoeff_field_apply' a m y := by
    have h := Y.ncoeff_field_mode_sub_eq_finsum a A.vacuum y m (-1)
    have hz (i : ℕ) :
        ((A.adjointWeakModule.field a)[[(i : ℤ)]]) A.vacuum = 0 := by
      rw [FormalVertexAxioms.adjointWeakModule_field]
      exact A.ncoeff_field_apply_vacuum_of_nonneg a i (Int.natCast_nonneg i)
    simp only [hz, map_zero, LinearMap.zero_apply, smul_zero, finsum_zero] at h
    exact (sub_eq_zero.mp h).symm

/-- The vacuum-mode morphism evaluates the −1 coefficient on the vacuum. -/
@[simp]
theorem vacuumModeHom_apply (y : N) : Y.vacuumModeHom y = Y.mode (-1) A.vacuum y := (rfl)

/-- The underlying linear map of the vacuum-mode morphism is the −1 mode at the vacuum. -/
@[simp]
theorem toLinearMap_vacuumModeHom : Y.vacuumModeHom.toLinearMap = Y.mode (-1) A.vacuum := (rfl)

/-- An adjoint-input intertwining operator is determined by its vacuum-mode morphism. -/
theorem vacuumModeHom_injective :
    Function.Injective
      (vacuumModeHom : IntertwiningOperator A.adjointWeakModule C D → Hom C D) := by
  intro Y Z h
  apply sub_eq_zero.mp
  have hv (r : K) (y : N) : (Y - Z).mode r A.vacuum y = 0 := by
    by_cases hr : r = -1
    · subst r
      simpa only [mode_sub, Pi.sub_apply, LinearMap.sub_apply, vacuumModeHom_apply] using
        sub_eq_zero.mpr (congrArg (fun f : Hom C D ↦ f y) h)
    · rw [(Y - Z).mode_vacuum_eq_zero_of_ne hr, LinearMap.zero_apply]
  apply mode_injective
  funext r
  refine LinearMap.ext fun a ↦ LinearMap.ext fun y ↦ ?_
  have hj := (Y - Z).mode_ncoeff_field_eq_finsum a A.vacuum y (-1) r
  simpa only [hv, map_zero, smul_zero, sub_zero, finsum_zero,
    FormalVertexAxioms.adjointWeakModule_field, A.ncoeff_neg_one_field_apply_vacuum,
    mode_zero, Pi.zero_apply, LinearMap.zero_apply] using hj

end Vacuum

end IntertwiningOperator

/-! ### The module state-field correspondence as an intertwining operator

The construction follows the module-intertwiner construction in Lean_VOA by Fedor K. Popov
and contributors (Apache 2.0), in the ModuleY section of Intertwining/Huang/Intertwining.lean
at commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1.
-/

variable (B : A.WeakModule M)

private def stateFieldMode : K → V →ₗ[K] M →ₗ[K] M :=
  Function.extend (Int.cast : ℤ → K)
    (fun n ↦ (LinearMap.proj n).comp (VertexOperator.ncoeff.comp B.field)) 0

private theorem stateFieldMode_intCast (n : ℤ) (a : V) :
    B.stateFieldMode (n : K) a = (B.field a)[[n]] := by
  rw [stateFieldMode, Int.cast_injective.extend_apply]
  rfl

private theorem stateFieldMode_eq_zero {r : K} (h : ¬ ∃ n : ℤ, (n : K) = r) :
    B.stateFieldMode r = 0 :=
  Function.extend_apply' _ _ _ h

private theorem stateFieldMode_add_intCast_eq_zero {r : K}
    (h : ¬ ∃ n : ℤ, (n : K) = r) (n : ℤ) : B.stateFieldMode (r + n) = 0 := by
  apply B.stateFieldMode_eq_zero
  rintro ⟨k, hk⟩
  exact h ⟨k - n, by rw [Int.cast_sub, hk, add_sub_cancel_right]⟩

private theorem stateFieldMode_truncation (a : V) (x : M) (r : K) :
    ∃ d : ℕ, ∀ i : ℕ, d ≤ i → B.stateFieldMode (r + i) a x = 0 := by
  by_cases h : ∃ n : ℤ, (n : K) = r
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨d, hd⟩ := (B.field a).exists_forall_ncoeff_add_apply_eq_zero x n
    refine ⟨d, fun i hi ↦ ?_⟩
    rw [← Int.cast_natCast, ← Int.cast_add, B.stateFieldMode_intCast]
    exact hd i hi
  · refine ⟨0, fun i _ ↦ ?_⟩
    rw [← Int.cast_natCast, B.stateFieldMode_add_intCast_eq_zero h]
    simp

variable [HasUniqueDiv V]

private theorem stateFieldMode_translation (r : K) (a : V) (x : M) :
    B.stateFieldMode r (A.adjointWeakModule.L (-1) a) x =
      (-r) • B.stateFieldMode (r - 1) a x := by
  by_cases h : ∃ n : ℤ, (n : K) = r
  · obtain ⟨n, rfl⟩ := h
    rw [A.L_adjointWeakModule, A.L_neg_one_eq_translation, ← Int.cast_one, ← Int.cast_sub,
      B.stateFieldMode_intCast, B.stateFieldMode_intCast, B.ncoeff_field_translation,
      LinearMap.smul_apply, ← Int.cast_neg, Int.cast_smul_eq_zsmul K]
  · have hprev : B.stateFieldMode (r - 1) = 0 := by
      simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
        B.stateFieldMode_add_intCast_eq_zero h (-1)
    simp only [B.stateFieldMode_eq_zero h, hprev, LinearMap.zero_apply, smul_zero]

private theorem stateFieldMode_jacobi (a b : V) (x : M) (m n : ℤ) (r : K) :
    (∑ᶠ i : ℕ, Ring.choose m i • B.stateFieldMode (m + r - i)
      (((A.adjointWeakModule.field a)[[n + i]]) b) x) =
    ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
      (((B.field a)[[m + n - i]]) (B.stateFieldMode (r + i) b x) -
        (n.negOnePow : ℤ) • B.stateFieldMode (n + r - i) b (((B.field a)[[m + i]]) x)) := by
  by_cases h : ∃ k : ℤ, (k : K) = r
  · obtain ⟨k, rfl⟩ := h
    have hshift (s : ℤ) (i : ℕ) :
        (s : K) + (k : K) - i = ((s + k - i : ℤ) : K) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_natCast]
    have hadd (i : ℕ) : (k : K) + i = ((k + i : ℤ) : K) := by
      rw [Int.cast_add, Int.cast_natCast]
    simpa only [hshift, hadd, B.stateFieldMode_intCast,
      FormalVertexAxioms.adjointWeakModule_field] using B.jacobi a b x m n k
  · have hshift (s : ℤ) (i : ℕ) : B.stateFieldMode ((s : K) + r - i) = 0 := by
      rw [add_comm (s : K) r, add_sub_assoc, ← Int.cast_natCast, ← Int.cast_sub]
      exact B.stateFieldMode_add_intCast_eq_zero h _
    have hadd (i : ℕ) : B.stateFieldMode (r + i) = 0 := by
      rw [← Int.cast_natCast]
      exact B.stateFieldMode_add_intCast_eq_zero h _
    simp only [hshift, hadd, LinearMap.zero_apply, map_zero, smul_zero, sub_zero, finsum_zero]

/-- A weak module's state-field correspondence is an intertwining operator of type
(M; V M). Its integer modes are the module field's normalized coefficients, and its
nonintegral modes vanish. -/
def toIntertwiningOperator : IntertwiningOperator A.adjointWeakModule B B where
  mode := B.stateFieldMode
  exists_forall_mode_add_eq_zero := B.stateFieldMode_truncation
  mode_L_neg_one := B.stateFieldMode_translation
  jacobi := B.stateFieldMode_jacobi

/-- At an integral index the module intertwiner acts by the corresponding state mode. -/
@[simp] theorem toIntertwiningOperator_mode_intCast (n : ℤ) (a : V) :
    B.toIntertwiningOperator.mode (n : K) a = (B.field a)[[n]] :=
  B.stateFieldMode_intCast n a

/-- At a nonintegral index every coefficient of the module intertwiner vanishes. -/
theorem toIntertwiningOperator_mode_eq_zero {r : K} (h : ¬ ∃ n : ℤ, (n : K) = r) :
    B.toIntertwiningOperator.mode r = 0 :=
  B.stateFieldMode_eq_zero h

/-- Evaluating the module intertwiner on the vacuum at mode −1 gives the identity. -/
@[simp] theorem toIntertwiningOperator_mode_neg_one_vacuum :
    B.toIntertwiningOperator.mode (-1 : K) A.vacuum = 1 := by
  rw [← Int.cast_one, ← Int.cast_neg, B.toIntertwiningOperator_mode_intCast]
  simp

namespace IntertwiningOperator

/-! ### The vacuum-coefficient equivalence

An intertwining operator of type `(D; V C)` is determined by the morphism `C → D` given by its
vacuum coefficient, and every morphism `g : C → D` arises this way, from the module intertwiner of
`C` postcomposed with `g`. -/

section VacuumEquiv

variable {C : A.WeakModule N} {D : A.WeakModule P}

/-- The module intertwiner of `C`, postcomposed with a morphism `g`, has vacuum coefficient `g`. -/
@[simp]
theorem vacuumModeHom_map_toIntertwiningOperator (g : Hom C D) :
    (C.toIntertwiningOperator.map (Hom.id _) (Hom.id C) g).vacuumModeHom = g := by
  ext y
  simp

/-- Every adjoint-input intertwining operator is the module intertwiner of its second input
postcomposed with its vacuum coefficient. -/
theorem map_toIntertwiningOperator_vacuumModeHom
    (Y : IntertwiningOperator A.adjointWeakModule C D) :
    C.toIntertwiningOperator.map (Hom.id _) (Hom.id C) Y.vacuumModeHom = Y :=
  vacuumModeHom_injective (vacuumModeHom_map_toIntertwiningOperator _)

/-- The integral modes of an adjoint-input intertwining operator are the module modes followed by
the vacuum coefficient: `Y_n(a, y) = Y_{-1}(1, a_n y)`. -/
theorem mode_intCast_apply (Y : IntertwiningOperator A.adjointWeakModule C D) (n : ℤ) (a : V)
    (y : N) : Y.mode n a y = Y.vacuumModeHom (((C.field a)[[n]]) y) := by
  conv_lhs => rw [← map_toIntertwiningOperator_vacuumModeHom Y]
  simp

/-- An adjoint-input intertwining operator has no nonintegral modes. -/
theorem mode_eq_zero_of_not_exists_intCast (Y : IntertwiningOperator A.adjointWeakModule C D)
    {r : K} (h : ¬ ∃ n : ℤ, (n : K) = r) : Y.mode r = 0 := by
  rw [← map_toIntertwiningOperator_vacuumModeHom Y]
  ext a y
  simp [C.toIntertwiningOperator_mode_eq_zero h]

variable (C D) in
/-- **The vacuum-coefficient equivalence** `I(V, C; D) ≃ Hom(C, D)`: an intertwining operator
`Y` of type `(D; V C)` corresponds to the morphism `Y_{-1}(1, -)`, and a morphism `g` to the
intertwining operator `g ∘ Y_C`, whose nonintegral modes vanish. -/
def vacuumModeEquiv : IntertwiningOperator A.adjointWeakModule C D ≃ₗ[K] Hom C D where
  toFun := vacuumModeHom
  map_add' Y Z := by
    ext y
    simp
  map_smul' c Y := by
    ext y
    simp
  invFun g := C.toIntertwiningOperator.map (Hom.id _) (Hom.id C) g
  left_inv := map_toIntertwiningOperator_vacuumModeHom
  right_inv := vacuumModeHom_map_toIntertwiningOperator

/-- The vacuum-coefficient equivalence takes the vacuum coefficient. -/
@[simp]
theorem vacuumModeEquiv_apply (Y : IntertwiningOperator A.adjointWeakModule C D) :
    vacuumModeEquiv C D Y = Y.vacuumModeHom := (rfl)

/-- The inverse of the vacuum-coefficient equivalence postcomposes the module intertwiner. -/
@[simp]
theorem vacuumModeEquiv_symm_apply (g : Hom C D) :
    (vacuumModeEquiv C D).symm g = C.toIntertwiningOperator.map (Hom.id _) (Hom.id C) g := (rfl)

end VacuumEquiv

end IntertwiningOperator

end TauCeti.FormalVertexAxioms.WeakModule
