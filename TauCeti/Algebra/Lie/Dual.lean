/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Algebra.Lie.Schur
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The dual of a Lie module and invariant bilinear forms

The dual `M* = Module.Dual R M` of a Lie module carries the contragredient action
`⁅x, f⁆ m = - f ⁅x, m⁆` (Mathlib's `Module.Dual.instLieRingModule`). This file records the
facts about it that invariant forms and self-duality statements need: irreducibility of the dual,
the dictionary
between invariant bilinear forms and morphisms `M → M*`, and the equivalence `M ≃ M*` induced by a
nondegenerate invariant form, proportionality and nondegeneracy of invariant forms. The dictionary
and nondegeneracy results hold over any commutative ring. Proportionality, flip detection and
`M ≃ M*` require a field and a finite-dimensional module. An integer eigenspace decomposition
for one element passes
to the dual, which is how polynomial functions on a module inherit a grading from such an
element. Over an integral domain, eigenvectors of an element on a module and its dual pair to
zero unless their weights sum to zero.

The first is that irreducibility passes to the dual in finite dimensions. If `N ≤ M*` is stable
under the action then so is the set of vectors every functional in `N` kills, because `⁅x, f⁆`
again lies in `N`. A nonzero `N` has a proper annihilator, hence a zero one, and in finite
dimensions that forces `N = ⊤`.

The second is that an invariant bilinear form on `M` is the same datum as a morphism `M → M*`. That
dictionary is already Mathlib's: a bilinear form on `M` *is* a linear map `M → M*`, both
`LinearMap.BilinForm` and `Module.Dual` being abbreviations; `LinearMap.BilinForm.lieInvariant_iff`
says that invariance is exactly membership of the maximal trivial submodule; and
`LieModule.maxTrivLinearMapEquivLieModuleHom` is the `R`-linear equivalence between that submodule
and the morphism space. From this dictionary only the consequence for nonvanishing is recorded
here. For an irreducible `M` Schur's lemma then upgrades a nonzero morphism to an equivalence, so
carrying a nonzero invariant form and being self-dual are the same condition.

The third is that, without irreducibility, a nondegenerate invariant form on a finite-dimensional
module is itself such an equivalence: the linear equivalence `LinearMap.BilinForm.toDual` commutes
with the actions. For the Killing form of a semisimple Lie algebra this identifies the adjoint and
coadjoint modules.

Finally, contraction of `Module.Dual R V ⊗[R] M` against `V` intertwines the diagonal tensor action
with the commutator action on linear maps from `V` to `M`. This gives equivariance of evaluation in
iterated dual tensor powers.

## Main results

* `LieSubmodule.dualCoannihilator`: the Lie submodule of `M` annihilated by every functional
  in a Lie submodule of `M*`, refining `Submodule.dualCoannihilator`.
* `LieModuleHom.lieInvariant_coe`: a morphism `M → M*`, read as a bilinear form on `M`, is
  invariant.
* `LinearMap.BilinForm.map_lie_of_lieInvariant`: conversely, an invariant bilinear form `B` sends
  `⁅x, m⁆` to `⁅x, B m⁆`.
* `TauCeti.LieModule.exists_ne_zero_lieInvariant_iff_exists_ne_zero_lieModuleHom`: a nonzero
  invariant bilinear form on `M` is a nonzero morphism `M → M*`, over any commutative ring.
* `LinearMap.BilinForm.lieModuleEquivDual`: a nondegenerate invariant bilinear form on a
  finite-dimensional Lie module `M` is an equivalence of Lie modules `M ≃ M*`.
* `LinearMap.BilinForm.exists_eq_smul_of_lieInvariant_of_forall_eq_smul_id`: when every Lie
  endomorphism is scalar, every invariant form is proportional to a given nondegenerate one.
* `LinearMap.BilinForm.nondegenerate_of_lieInvariant_of_ne_zero`: a nonzero invariant form on
  an irreducible Lie module is nondegenerate over any commutative ring,
  without finite-dimensionality.
* `LinearMap.BilinForm.exists_eq_smul_of_lieInvariant_of_isIrreducible`: scalar Lie endomorphisms
  imply proportionality to any nonzero invariant form on a finite-dimensional irreducible module.
* `LinearMap.BilinForm.flip_eq_smul_iff_restrict_of_lieInvariant_of_isIrreducible`: a nonzero
  restriction detects the flip scalar of such a form.
* `LinearMap.BilinForm.lieInvariant_flip`: the flip of an invariant bilinear form is invariant.
* `TauCeti.LieModule.isIrreducible_dual`: **the dual of a finite-dimensional irreducible Lie module
  is irreducible.**
* `TauCeti.LieModule.exists_ne_zero_lieInvariant_iff_nonempty_lieModuleEquiv_dual`: **a
  finite-dimensional irreducible Lie module carries a nonzero invariant bilinear form exactly when
  it is equivalent to its dual.**
* `TauCeti.LieModule.iSup_eigenspace_toEnd_dual_eq_top`: if a finite-dimensional Lie module is
  the direct sum of the integer eigenspaces of `x`, then the integer eigenspaces of `x` acting on
  the dual span the dual.
* `Module.Dual.apply_eq_zero_of_mem_eigenspace`: eigenvectors of `x` on a module and its dual pair
  to zero if the sum of their weights is regular.
* `TauCeti.dualTensorHom_lie_apply`: contraction `Module.Dual R V ⊗[R] M → (V →ₗ[R] M)` carries the
  diagonal action to the commutator action.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.1.
* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre I, §3.3.
-/

public section

open Module (Dual finrank)

universe u v w

/-! ### Annihilators of Lie submodules of the dual -/

namespace LieSubmodule

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The vectors of `M` annihilated by every functional in a Lie submodule `N` of the dual. It is a
Lie submodule because `N` is: if `f m = 0` for every `f ∈ N`, then `f ⁅x, m⁆ = -⁅x, f⁆ m = 0`,
the functional `⁅x, f⁆` again lying in `N`. -/
def dualCoannihilator (N : LieSubmodule R L (Dual R M)) : LieSubmodule R L M where
  __ := N.toSubmodule.dualCoannihilator
  lie_mem {x m} hm := by
    simp only [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
      Submodule.mem_toAddSubmonoid, Submodule.mem_dualCoannihilator,
      LieSubmodule.mem_toSubmodule] at hm ⊢
    intro f hf
    have h := hm ⁅x, f⁆ (N.lie_mem hf)
    rwa [Module.Dual.lie_apply, neg_eq_zero] at h

@[simp]
theorem mem_dualCoannihilator {N : LieSubmodule R L (Dual R M)} {m : M} :
    m ∈ N.dualCoannihilator ↔ ∀ f ∈ N, f m = 0 := by
  simp [dualCoannihilator, ← LieSubmodule.mem_toSubmodule, Submodule.mem_dualCoannihilator]

@[simp]
theorem dualCoannihilator_toSubmodule (N : LieSubmodule R L (Dual R M)) :
    N.dualCoannihilator.toSubmodule = N.toSubmodule.dualCoannihilator := by
  ext m
  simp [Submodule.mem_dualCoannihilator]

/-- Only the zero submodule of the dual annihilates all of `M`. -/
theorem eq_bot_of_dualCoannihilator_eq_top {N : LieSubmodule R L (Dual R M)}
    (h : N.dualCoannihilator = ⊤) : N = ⊥ := by
  have hall : ∀ m : M, m ∈ N.dualCoannihilator := by simp [h]
  refine _root_.eq_bot_iff.mpr fun f hf => ?_
  have hf0 : f = 0 := LinearMap.ext fun m => mem_dualCoannihilator.mp (hall m) f hf
  simp [hf0]

end LieSubmodule

/-! ### Invariant bilinear forms as morphisms to the dual -/

namespace LieModuleHom

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **A morphism `M → M*` is an invariant bilinear form.** A morphism of Lie modules lies in the
maximal trivial submodule of the space of linear maps
(`LieModule.maxTrivLinearMapEquivLieModuleHom`), and for a linear map `M → M*`, that is a bilinear
form on `M`, membership of the maximal trivial submodule is invariance
(`LinearMap.BilinForm.lieInvariant_iff`). -/
theorem lieInvariant_coe (f : M →ₗ⁅R,L⁆ Dual R M) :
    LinearMap.BilinForm.lieInvariant L (f : LinearMap.BilinForm R M) := by
  rw [LinearMap.BilinForm.lieInvariant_iff,
    ← LieModule.toLinearMap_maxTrivLinearMapEquivLieModuleHom_symm f]
  exact (LieModule.maxTrivLinearMapEquivLieModuleHom.symm f).property

end LieModuleHom

namespace LinearMap.BilinForm

section Flip

variable {R L M : Type*} [CommRing R] [LieRing L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] {B : LinearMap.BilinForm R M}

/-- The flip of an invariant bilinear form is invariant: invariance is the equation
`B ⁅x, y⁆ z = -B y ⁅x, z⁆`, and reading it with the roles of `y` and `z` exchanged is the same
equation for the flip. -/
theorem lieInvariant_flip (hB : B.lieInvariant L) :
    LinearMap.BilinForm.lieInvariant L (LinearMap.flip B) := fun x y z => by
  simp only [LinearMap.flip_apply]
  rw [hB x z y, neg_neg]

end Flip

section CommRing

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- **An invariant bilinear form is a map of Lie modules into the dual.** If
`B ⁅x, m⁆ n = -B m ⁅x, n⁆`, then `m ↦ B m` sends `⁅x, m⁆` to the action `⁅x, B m⁆ = -(B m) ∘ x`
of `x` on the linear form `B m`. This is the converse of `LieModuleHom.lieInvariant_coe`. -/
theorem map_lie_of_lieInvariant {B : LinearMap.BilinForm R M} (hB : B.lieInvariant L) (x : L)
    (m : M) : B ⁅x, m⁆ = ⁅x, B m⁆ := by
  ext n
  rw [Dual.lie_apply, hB]

/-- A nonzero invariant bilinear form on an irreducible Lie module is left-separating over
any commutative ring. Its associated morphism to the dual has zero kernel by Schur's lemma. -/
theorem separatingLeft_of_lieInvariant_of_ne_zero [LieModule.IsIrreducible R L M]
    {B : LinearMap.BilinForm R M} (hBL : B.lieInvariant L) (hB : B ≠ 0) :
    B.SeparatingLeft := by
  let f : M →ₗ⁅R,L⁆ Dual R M := LieModule.maxTrivLinearMapEquivLieModuleHom
    ⟨B, (LinearMap.BilinForm.lieInvariant_iff B).mp hBL⟩
  have hf : f ≠ 0 := by simpa [f, Submodule.mk_eq_zero] using hB
  apply LinearMap.separatingLeft_iff_ker_eq_bot.mpr
  apply LinearMap.ker_eq_bot_of_injective
  simpa only [f, LieModule.coe_maxTrivLinearMapEquivLieModuleHom, Subtype.coe_mk] using
    (TauCeti.LieModule.injective_of_ne_zero hf)

/-- A nonzero invariant bilinear form on an irreducible Lie module is nondegenerate over
any commutative ring, without finite-dimensionality. Apply domain Schur injectivity to the form
and its flip to obtain separation on both sides. -/
theorem nondegenerate_of_lieInvariant_of_ne_zero [LieModule.IsIrreducible R L M]
    {B : LinearMap.BilinForm R M} (hBL : B.lieInvariant L) (hB : B ≠ 0) :
    B.Nondegenerate := by
  refine ⟨separatingLeft_of_lieInvariant_of_ne_zero hBL hB, ?_⟩
  apply LinearMap.flip_separatingLeft.mp
  apply separatingLeft_of_lieInvariant_of_ne_zero (LinearMap.BilinForm.lieInvariant_flip hBL)
  intro h
  apply hB
  ext x y
  simpa only [LinearMap.flip_apply, LinearMap.zero_apply] using
    congrArg (fun F : LinearMap.BilinForm R M ↦ F y x) h

end CommRing

section Field

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]

/-- **A nondegenerate invariant bilinear form identifies a Lie module with its dual.** For a
nondegenerate bilinear form `B` on a finite-dimensional Lie module `M`, invariant under `L`, the
linear equivalence `m ↦ B m` of `M` with `M*` (`LinearMap.BilinForm.toDual`) is an equivalence of
Lie modules. -/
noncomputable def lieModuleEquivDual (B : LinearMap.BilinForm K M) (hB : B.Nondegenerate)
    (hBL : B.lieInvariant L) : M ≃ₗ⁅K,L⁆ Dual K M where
  __ := B.toDual hB
  map_lie' {x m} := map_lie_of_lieInvariant hBL x m

/-- The Lie module equivalence `M ≃ M*` of a nondegenerate invariant form `B` sends `m` to the
linear form `n ↦ B m n`. -/
@[simp]
theorem lieModuleEquivDual_apply (B : LinearMap.BilinForm K M) (hB : B.Nondegenerate)
    (hBL : B.lieInvariant L) (m n : M) : B.lieModuleEquivDual hB hBL m n = B m n :=
  (rfl)

/-- The inverse of the Lie module equivalence `M ≃ M*` of a nondegenerate invariant form `B` sends
a linear form `f` to the element `m` with `B m n = f n` for all `n`. -/
@[simp]
theorem apply_lieModuleEquivDual_symm_apply (B : LinearMap.BilinForm K M) (hB : B.Nondegenerate)
    (hBL : B.lieInvariant L) (f : Dual K M) (n : M) :
    B ((B.lieModuleEquivDual hB hBL).symm f) n = f n :=
  B.apply_toDual_symm_apply (hB := hB) f n

/-- The linear equivalence underlying `LinearMap.BilinForm.lieModuleEquivDual` is
`LinearMap.BilinForm.toDual`. -/
@[simp]
theorem toLinearEquiv_lieModuleEquivDual (B : LinearMap.BilinForm K M) (hB : B.Nondegenerate)
    (hBL : B.lieInvariant L) : (B.lieModuleEquivDual hB hBL : M ≃ₗ[K] Dual K M) = B.toDual hB :=
  (rfl)

/-- If every Lie endomorphism is scalar, invariant bilinear forms are proportional to any
given nondegenerate invariant form. No irreducibility or algebraic closure is assumed. -/
theorem exists_eq_smul_of_lieInvariant_of_forall_eq_smul_id
    (hM : ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id)
    {B Ψ : LinearMap.BilinForm K M} (hB : B.Nondegenerate) (hBL : B.lieInvariant L)
    (hΨ : Ψ.lieInvariant L) : ∃ c : K, Ψ = c • B := by
  let f : M →ₗ⁅K,L⁆ Dual K M := _root_.LieModule.maxTrivLinearMapEquivLieModuleHom
    ⟨Ψ, (LinearMap.BilinForm.lieInvariant_iff Ψ).mp hΨ⟩
  let e := B.lieModuleEquivDual hB hBL
  obtain ⟨c, hc⟩ := hM (e.symm.toLieModuleHom.comp f)
  refine ⟨c, ?_⟩
  ext x y
  have hx : e.symm (f x) = c • x := by
    simpa [LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom] using
      LieModuleHom.congr_fun hc x
  calc
    Ψ x y = (f x) y := by simp [f]
    _ = B (e.symm (f x)) y := by simp [e]
    _ = B (c • x) y := congrArg (fun z ↦ B z y) hx
    _ = (c • B) x y := by simp

/-- Invariant forms on a finite-dimensional irreducible Lie module over a field are proportional
to any nonzero invariant form when every Lie endomorphism is scalar. -/
theorem exists_eq_smul_of_lieInvariant_of_isIrreducible [LieModule.IsIrreducible K L M]
    (hM : ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id)
    {B Ψ : LinearMap.BilinForm K M} (hB : B ≠ 0) (hBL : B.lieInvariant L)
    (hΨ : Ψ.lieInvariant L) : ∃ c : K, Ψ = c • B :=
  exists_eq_smul_of_lieInvariant_of_forall_eq_smul_id hM
    (nondegenerate_of_lieInvariant_of_ne_zero hBL hB) hBL hΨ

/-- On a finite-dimensional irreducible Lie module over a field whose Lie endomorphisms are
scalar, the flip scalar of an invariant form is detected on any subspace with nonzero
restriction. No stability of the subspace or additional nondegeneracy hypothesis is required. -/
theorem flip_eq_smul_iff_restrict_of_lieInvariant_of_isIrreducible
    [LieModule.IsIrreducible K L M]
    (hM : ∀ f : M →ₗ⁅K,L⁆ M, ∃ c : K, f = c • LieModuleHom.id)
    {B : LinearMap.BilinForm K M} (hBL : B.lieInvariant L)
    (W : Submodule K M) (hW : B.restrict W ≠ 0) (s : K) :
    B.flip = s • B ↔ (B.restrict W).flip = s • B.restrict W := by
  have hB : B ≠ 0 := fun h0 ↦ hW (by
    ext x y
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      h0, LinearMap.zero_apply])
  exact flip_eq_smul_iff_restrict_of_exists_eq_smul
    (exists_eq_smul_of_lieInvariant_of_isIrreducible hM hB hBL
      (LinearMap.BilinForm.lieInvariant_flip hBL)) W hW s

end Field

end LinearMap.BilinForm

namespace TauCeti.LieModule

section CommRing

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [_root_.LieModule R L M]

/-- **A nonzero invariant bilinear form is a nonzero morphism to the dual.** A bilinear form on `M`
is a linear map `M → M*`, invariance of the form is membership of the maximal trivial submodule
(`LinearMap.BilinForm.lieInvariant_iff`), and `LieModule.maxTrivLinearMapEquivLieModuleHom` is the
linear equivalence of that submodule with the morphism space, so it matches the nonzero forms with
the nonzero morphisms. -/
theorem exists_ne_zero_lieInvariant_iff_exists_ne_zero_lieModuleHom :
    (∃ Φ : LinearMap.BilinForm R M, Φ ≠ 0 ∧ Φ.lieInvariant L) ↔
      ∃ f : M →ₗ⁅R,L⁆ Dual R M, f ≠ 0 := by
  constructor
  · rintro ⟨Φ, hΦ0, hΦ⟩
    refine ⟨_root_.LieModule.maxTrivLinearMapEquivLieModuleHom
      ⟨Φ, (LinearMap.BilinForm.lieInvariant_iff Φ).mp hΦ⟩, ?_⟩
    simpa [Submodule.mk_eq_zero] using hΦ0
  · rintro ⟨f, hf0⟩
    refine ⟨(f : LinearMap.BilinForm R M), fun h => hf0 (LieModuleHom.ext fun m => ?_),
      f.lieInvariant_coe⟩
    simpa using congrArg (fun Φ : LinearMap.BilinForm R M => Φ m) h

end CommRing

/-! ### Irreducibility of the dual -/

section Field

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [_root_.LieModule K L M]
variable [FiniteDimensional K M] [_root_.LieModule.IsIrreducible K L M]

/-- **The dual of a finite-dimensional irreducible Lie module is irreducible.** A nonzero Lie
submodule `N` of `M*` does not annihilate all of `M`, so its annihilator is a proper Lie submodule
of `M` and therefore zero; the dimension count for annihilators in a finite-dimensional space then
makes `N` all of `M*`. -/
theorem isIrreducible_dual : _root_.LieModule.IsIrreducible K L (Dual K M) := by
  have _i : Nontrivial M := _root_.LieModule.nontrivial_of_isIrreducible K L M
  have hpos : 0 < finrank K M := Module.finrank_pos
  have _j : Nontrivial (Dual K M) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rwa [Subspace.dual_finrank_eq])
  refine _root_.LieModule.IsIrreducible.mk fun N hN => ?_
  have hbot : N.dualCoannihilator = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun h =>
      hN (LieSubmodule.eq_bot_of_dualCoannihilator_eq_top h)
  have hrank : finrank K N.toSubmodule = finrank K (Dual K M) := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := K) (V := M) N.toSubmodule
    rw [← LieSubmodule.dualCoannihilator_toSubmodule, hbot] at h
    simpa [Subspace.dual_finrank_eq] using h
  rw [← LieSubmodule.toSubmodule_eq_top]
  exact Submodule.eq_top_of_finrank_eq hrank

/-! ### Self-duality -/

/-- **A finite-dimensional irreducible Lie module carries a nonzero invariant bilinear form exactly
when it is self-dual.** The form is a morphism `M → M*`, and by Schur's lemma a nonzero morphism
between the irreducible modules `M` and `M*` is an equivalence. -/
theorem exists_ne_zero_lieInvariant_iff_nonempty_lieModuleEquiv_dual :
    (∃ Φ : LinearMap.BilinForm K M, Φ ≠ 0 ∧ Φ.lieInvariant L) ↔
      Nonempty (M ≃ₗ⁅K,L⁆ Dual K M) := by
  have _i := isIrreducible_dual (K := K) (L := L) (M := M)
  rw [exists_ne_zero_lieInvariant_iff_exists_ne_zero_lieModuleHom,
    ← nonempty_lieModuleEquiv_iff_exists_ne_zero]

end Field

/-! ### Integer eigenspaces of the dual -/

section Eigenspace

variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [_root_.LieModule K L M]
variable [FiniteDimensional K M]

/-- **Integer weight decompositions pass to the dual.** If a finite-dimensional Lie module `M` is
the internal direct sum of the eigenspaces of `x` at the integers, then the eigenspaces of `x` at
the integers span the dual `M*`. The dual basis of a basis of eigenvectors of weights `jᵢ` consists
of eigenvectors of weights `-jᵢ`, because `⁅x, φ⁆ m = -φ ⁅x, m⁆`. -/
theorem iSup_eigenspace_toEnd_dual_eq_top {x : L}
    (hx : DirectSum.IsInternal fun j : ℤ ↦ (_root_.LieModule.toEnd K L M x).eigenspace (j : K)) :
    ⨆ j : ℤ, (_root_.LieModule.toEnd K L (Dual K M) x).eigenspace (j : K) = ⊤ := by
  classical
  let b := hx.collectedBasis fun j : ℤ ↦
    Module.Basis.ofVectorSpace K ((_root_.LieModule.toEnd K L M x).eigenspace (j : K))
  have := Module.Finite.finite_basis b
  rw [eq_top_iff, ← b.dualBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.mem_iSup_of_mem (-i.1) (Module.End.mem_eigenspace_iff.2 (b.ext fun k ↦ ?_))
  have hk : _root_.LieModule.toEnd K L M x (b k) = (k.1 : K) • b k :=
    Module.End.mem_eigenspace_iff.1 (hx.collectedBasis_mem _ k)
  rw [_root_.LieModule.toEnd_apply_apply] at hk
  rw [_root_.LieModule.toEnd_apply_apply, Module.Dual.lie_apply, hk, LinearMap.smul_apply,
    map_smul, b.dualBasis_apply_self]
  split_ifs with h <;> simp [h]

end Eigenspace

end TauCeti.LieModule

namespace Module.Dual

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Eigenvectors in a module and its contragredient dual pair to zero if the sum of their weights
is regular, for instance if it is nonzero and `K` is a domain. No finite-dimensionality or
semisimplicity is required. -/
theorem apply_eq_zero_of_mem_eigenspace (φ : Dual K M) {x : L} {μ ν : K} {m : M}
    (hφ : φ ∈ (LieModule.toEnd K L (Dual K M) x).eigenspace μ)
    (hm : m ∈ (LieModule.toEnd K L M x).eigenspace ν) (hμν : IsSMulRegular K (μ + ν)) :
    φ m = 0 := by
  have H := LinearMap.congr_fun (Module.End.mem_eigenspace_iff.mp hφ) m
  have hm' : ⁅x, m⁆ = ν • m := Module.End.mem_eigenspace_iff.mp hm
  simp only [LieModule.toEnd_apply_apply, Module.Dual.lie_apply, hm', map_smul,
    LinearMap.smul_apply, smul_eq_mul] at H
  exact isSMulRegular_iff_right_eq_zero_of_smul.1 hμν _ (by rw [smul_eq_mul]; linear_combination -H)

end Module.Dual

namespace TauCeti

open scoped TensorProduct

variable {R L V M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The contraction of `⁅a, u⁆` against `X` is `a` applied to the contraction of `u` against `X`,
minus the contraction of `u` against `⁅a, X⁆`. -/
@[simp]
theorem dualTensorHom_lie_apply (a : L) (u : Module.Dual R V ⊗[R] M) (X : V) :
    dualTensorHom R V M ⁅a, u⁆ X =
      ⁅a, dualTensorHom R V M u X⁆ - dualTensorHom R V M u ⁅a, X⁆ := by
  induction u using TensorProduct.inductionOn with
  | tmul f m =>
    rw [TensorProduct.LieModule.lie_tmul_right]
    simp only [map_add, LinearMap.add_apply, dualTensorHom_apply, Module.Dual.lie_apply,
      neg_smul, lie_smul, sub_eq_add_neg, add_comm]
  | add u v hu hv =>
    -- Pin the tensor bracket rather than letting rewriting infer the instance.
    have h : ⁅a, u + v⁆ = ⁅a, u⁆ + ⁅a, v⁆ :=
      (TensorProduct.LieModule.hasBracketAux (R := R) a).map_add u v
    rw [h, map_add, LinearMap.add_apply, hu, hv]
    simp only [map_add, LinearMap.add_apply, lie_add]
    abel

end TauCeti
