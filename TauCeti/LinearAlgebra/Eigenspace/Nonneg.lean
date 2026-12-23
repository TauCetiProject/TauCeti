/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Order.CompactlyGenerated.Basic
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.LinearAlgebra.Eigenspace.Smul

/-!
# The sum of the eigenspaces with non-negative eigenvalue

For an endomorphism `f` of a module over an ordered commutative ring, `f.nonnegEigenspaces` is the
sum of the eigenspaces `f.eigenspace μ` over the eigenvalues `μ ≥ 0`. The sum for `-f` is that of
the eigenspaces of `f` with non-positive eigenvalue (`Module.End.nonnegEigenspaces_neg`). For
`f = ad Y` with `Y` a real symmetric matrix, or more generally an element of a real reductive Lie
algebra acting diagonalizably with real eigenvalues, these are the parabolic subalgebra attached to
`Y` and its opposite, and the results below are the first facts about them.

* Independence of the eigenspaces makes the two sums meet exactly in the kernel of `f`
  (`Module.End.nonnegEigenspaces_inf_nonnegEigenspaces_neg`): the parabolic subalgebra of `Y`
  meets its opposite in the centralizer of `Y`, the Levi subalgebra.
* Over a linearly ordered ring every eigenvalue is either non-negative or non-positive, so the
  two sums together span the sum of all the eigenspaces
  (`Module.End.nonnegEigenspaces_sup_nonnegEigenspaces_neg`), the whole space when `f` is
  diagonalizable.
* If `f` is diagonalizable over a domain, `f x` lies in the sum only when `x` does
  (`Module.End.apply_mem_nonnegEigenspaces_iff`). For `f = ad Y` this makes the parabolic subalgebra
  of `Y` its own normalizer.
* On a subspace `p` stable under `f`, in finite dimension, the part of the sum lying in `p` is the
  sum for the restriction of `f` to `p` (`Submodule.inf_nonnegEigenspaces`). For `ad Y` this
  computes the sum on a Lie subalgebra of matrices containing `Y`.
* The adjoint operators of an associative algebra are derivations, so their eigenvalues add on
  products, and the sum of the eigenspaces of `mulLeft a - mulRight a` with non-negative
  eigenvalue is closed under multiplication
  (`Module.End.mul_mem_nonnegEigenspaces_mulLeft_sub_mulRight`), hence under commutators. It
  contains every element commuting with `a`
  (`Module.End.mem_nonnegEigenspaces_mulLeft_sub_mulRight_of_commute`).

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Ch. VII §7.
-/

public section

namespace Module.End

section LE

variable {R M : Type*} [CommRing R] [LE R] [AddCommGroup M] [Module R M]

/-- The sum of the eigenspaces of `f` with non-negative eigenvalue. -/
noncomputable def nonnegEigenspaces (f : End R M) : Submodule R M :=
  ⨆ (μ : R) (_ : 0 ≤ μ), f.eigenspace μ

/-- The sum of the eigenspaces of `f` with non-negative eigenvalue is the supremum of these
eigenspaces. -/
theorem nonnegEigenspaces_def (f : End R M) :
    f.nonnegEigenspaces = ⨆ (μ : R) (_ : 0 ≤ μ), f.eigenspace μ :=
  (rfl)

/-- The eigenspace of a non-negative eigenvalue lies in the sum of the eigenspaces with
non-negative eigenvalue. -/
theorem eigenspace_le_nonnegEigenspaces (f : End R M) {μ : R} (hμ : 0 ≤ μ) :
    f.eigenspace μ ≤ f.nonnegEigenspaces :=
  le_iSup₂_of_le μ hμ le_rfl

/-- The sum of the eigenspaces of `f` with non-negative eigenvalue lies in a submodule exactly when
each of these eigenspaces does. -/
theorem nonnegEigenspaces_le_iff {f : End R M} {p : Submodule R M} :
    f.nonnegEigenspaces ≤ p ↔ ∀ μ, 0 ≤ μ → f.eigenspace μ ≤ p :=
  iSup₂_le_iff

end LE

/-- The kernel of `f`, its eigenspace of eigenvalue `0`, lies in the sum of the eigenspaces with
non-negative eigenvalue. -/
theorem ker_le_nonnegEigenspaces {R M : Type*} [CommRing R] [Preorder R] [AddCommGroup M]
    [Module R M] (f : End R M) : LinearMap.ker f ≤ f.nonnegEigenspaces :=
  (eigenspace_zero f).symm.trans_le (eigenspace_le_nonnegEigenspaces f le_rfl)

/-- **Membership in the sum of the eigenspaces with non-negative eigenvalue is detected by `f`**,
for `f` diagonalizable: if `f x` is a sum of eigenvectors with non-negative eigenvalues, then the
components of `x` in the other eigenspaces vanish. -/
theorem apply_mem_nonnegEigenspaces_iff {R M : Type*} [CommRing R] [IsDomain R] [Preorder R]
    [AddCommGroup M] [Module R M] [IsTorsionFree R M] {f : End R M}
    (hf : ⨆ μ, f.eigenspace μ = ⊤) {x : M} :
    f x ∈ f.nonnegEigenspaces ↔ x ∈ f.nonnegEigenspaces := by
  -- Any sum of eigenspaces is stable under `f`.
  have hmaps (p : R → Prop) {y : M} (hy : y ∈ ⨆ (μ : R) (_ : p μ), f.eigenspace μ) :
      f y ∈ ⨆ (μ : R) (_ : p μ), f.eigenspace μ := by
    suffices h : ⨆ (μ : R) (_ : p μ), f.eigenspace μ ≤
        (⨆ (μ : R) (_ : p μ), f.eigenspace μ).comap f from h hy
    refine iSup₂_le fun μ hμ z hz ↦ ?_
    rw [Submodule.mem_comap, mem_eigenspace_iff.mp hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  refine ⟨fun h ↦ ?_, fun h ↦ hmaps (0 ≤ ·) h⟩
  -- Write `x = a + b` with `b` the part in the other eigenspaces; then `f b` lies in both sums.
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp <|
    ((iSup_split f.eigenspace (0 ≤ ·)).symm.trans hf).symm ▸ Submodule.mem_top (x := x)
  have hfb : f b ∈ f.nonnegEigenspaces :=
    (Submodule.add_mem_iff_right _ (hmaps (0 ≤ ·) ha)).mp (map_add f a b ▸ h)
  have hdisj := f.eigenspaces_iSupIndep.disjoint_biSup_biSup
    (disjoint_compl_right (a := Set.Ici (0 : R)))
  exact add_mem ha <| ker_le_nonnegEigenspaces f <|
    Submodule.disjoint_def.mp hdisj _ hfb (hmaps (¬ 0 ≤ ·) hb)

section PartialOrder

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [AddCommGroup M]
  [Module R M]

/-- The sum of the eigenspaces of `-f` with non-negative eigenvalue is the sum of the eigenspaces
of `f` with non-positive eigenvalue. -/
theorem nonnegEigenspaces_neg (f : End R M) :
    (-f).nonnegEigenspaces = ⨆ (μ : R) (_ : μ ≤ 0), f.eigenspace μ := by
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · rw [eigenspace_neg]
    exact le_iSup₂_of_le (-μ) (neg_nonpos.2 hμ) le_rfl
  · rw [← neg_neg μ, ← eigenspace_neg]
    exact eigenspace_le_nonnegEigenspaces _ (neg_nonneg.2 hμ)

/-- **The sums of the eigenspaces of `f` and of `-f` with non-negative eigenvalue meet in the
kernel of `f`.** The eigenspaces of `f` are independent, so a sum of eigenvectors with
non-negative eigenvalues equals one with non-positive eigenvalues only through the eigenvalue
`0`. -/
@[simp]
theorem nonnegEigenspaces_inf_nonnegEigenspaces_neg [IsDomain R] [IsTorsionFree R M]
    (f : End R M) : f.nonnegEigenspaces ⊓ (-f).nonnegEigenspaces = LinearMap.ker f := by
  -- Split off the eigenvalue `0`; the positive part is disjoint from the non-positive part.
  have hsplit : f.nonnegEigenspaces = f.eigenspace 0 ⊔ ⨆ (μ : R) (_ : 0 < μ), f.eigenspace μ :=
    le_antisymm
      (iSup₂_le fun μ hμ ↦ hμ.eq_or_lt.elim (fun h ↦ h ▸ le_sup_left)
        fun h ↦ le_sup_of_le_right (le_iSup₂_of_le μ h le_rfl))
      (sup_le (eigenspace_le_nonnegEigenspaces f le_rfl)
        (iSup₂_le fun μ hμ ↦ eigenspace_le_nonnegEigenspaces f (le_of_lt hμ)))
  have hdisj := f.eigenspaces_iSupIndep.disjoint_biSup_biSup
    (Set.Iic_disjoint_Ioi (le_refl (0 : R))).symm
  simp only [Set.mem_Ioi, Set.mem_Iic] at hdisj
  have h0 : f.eigenspace 0 ≤ ⨆ (μ : R) (_ : μ ≤ 0), f.eigenspace μ := le_iSup₂_of_le 0 le_rfl le_rfl
  rw [hsplit, nonnegEigenspaces_neg, sup_inf_assoc_of_le _ h0, hdisj.eq_bot, sup_bot_eq,
    eigenspace_zero]

end PartialOrder

section LinearOrder

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] [AddCommGroup M]
  [Module R M]

/-- Every eigenvalue is non-negative or non-positive, so the sums of the eigenspaces of `f` and of
`-f` with non-negative eigenvalue together span the sum of all the eigenspaces of `f`. -/
@[simp]
theorem nonnegEigenspaces_sup_nonnegEigenspaces_neg (f : End R M) :
    f.nonnegEigenspaces ⊔ (-f).nonnegEigenspaces = ⨆ μ, f.eigenspace μ := by
  rw [nonnegEigenspaces_neg]
  refine le_antisymm (sup_le (iSup₂_le fun μ _ ↦ le_iSup _ μ) (iSup₂_le fun μ _ ↦ le_iSup _ μ))
    (iSup_le fun μ ↦ ?_)
  rcases le_total 0 μ with h | h
  · exact le_sup_of_le_left (eigenspace_le_nonnegEigenspaces f h)
  · exact le_sup_of_le_right (le_iSup₂_of_le μ h le_rfl)

end LinearOrder

section Algebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The sum of the eigenspaces of `ad a` with non-negative eigenvalue is closed under
multiplication**, because the eigenvalues of the derivation `ad a = mulLeft a - mulRight a` add on
products. In particular it is closed under commutators. -/
theorem mul_mem_nonnegEigenspaces_mulLeft_sub_mulRight [PartialOrder R] [IsOrderedAddMonoid R]
    {a x y : A}
    (hx : x ∈ nonnegEigenspaces (LinearMap.mulLeft R a - LinearMap.mulRight R a))
    (hy : y ∈ nonnegEigenspaces (LinearMap.mulLeft R a - LinearMap.mulRight R a)) :
    x * y ∈ nonnegEigenspaces (LinearMap.mulLeft R a - LinearMap.mulRight R a) := by
  have had : LieAlgebra.ad R A a = LinearMap.mulLeft R a - LinearMap.mulRight R a :=
    congrFun (LieAlgebra.ad_eq_lmul_left_sub_lmul_right A) a
  rw [← had] at hx hy ⊢
  refine Submodule.mul_le.1 ?_ x hx y hy
  simp only [nonnegEigenspaces_def, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro ν hν μ hμ
  exact (LieAlgebra.eigenspace_ad_mul_le a μ ν).trans
    (eigenspace_le_nonnegEigenspaces _ (add_nonneg hμ hν))

/-- An element commuting with `a` lies in the sum of the eigenspaces of `ad a` with non-negative
eigenvalue, as an eigenvector of eigenvalue `0`. -/
theorem mem_nonnegEigenspaces_mulLeft_sub_mulRight_of_commute [Preorder R] {a x : A}
    (h : Commute a x) :
    x ∈ nonnegEigenspaces (LinearMap.mulLeft R a - LinearMap.mulRight R a) :=
  ker_le_nonnegEigenspaces _ (by simp [h.eq])

end Algebra

end Module.End

namespace Submodule

variable {K V : Type*} [Field K] [LE K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The non-negative eigenspaces of an endomorphism on an invariant subspace.** If `f` maps `p`
into itself, then the part of the sum of the eigenspaces of `f` with non-negative eigenvalue that
lies in `p` is the sum of the eigenspaces with non-negative eigenvalue of the restriction of `f`
to `p`. This is the analogue of `Submodule.inf_genEigenspace` for that sum. -/
theorem inf_nonnegEigenspaces (f : Module.End K V) (p : Submodule K V)
    (hfp : ∀ x ∈ p, f x ∈ p) :
    p ⊓ f.nonnegEigenspaces = (Module.End.nonnegEigenspaces (f.restrict hfp)).map p.subtype := by
  have hμ (μ : K) : (Module.End.eigenspace (f.restrict hfp) μ).map p.subtype =
      p ⊓ f.eigenspace μ :=
    (inf_genEigenspace f p hfp).symm
  simp only [Module.End.nonnegEigenspaces_def, map_iSup, hμ]
  set P := ⨆ (μ : K) (_ : 0 ≤ μ), p ⊓ f.eigenspace μ
  have hP : P ≤ p ⊓ f.nonnegEigenspaces :=
    iSup₂_le fun μ hμ ↦ inf_le_inf_left p (Module.End.eigenspace_le_nonnegEigenspaces f hμ)
  refine le_antisymm ?_ hP
  -- An element of `p` is a sum of eigenvectors in `p` (`Submodule.inf_iSup_genEigenspace`); those
  -- with eigenvalue `μ` with `¬ 0 ≤ μ` sum to an element of `f.nonnegEigenspaces` only if `0`.
  have hdisj := f.eigenspaces_iSupIndep.disjoint_biSup_biSup
    (disjoint_compl_right (a := {μ : K | 0 ≤ μ}))
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hdisj
  calc p ⊓ f.nonnegEigenspaces
      ≤ (P ⊔ ⨆ (μ : K) (_ : ¬ 0 ≤ μ), p ⊓ f.eigenspace μ) ⊓ (p ⊓ f.nonnegEigenspaces) := by
        refine le_inf ?_ le_rfl
        rw [← iSup_split, ← inf_iSup_genEigenspace hfp]
        exact inf_le_inf_left p (iSup₂_le fun μ _ ↦ le_iSup f.eigenspace μ)
    _ = P := by
        rw [sup_inf_assoc_of_le _ hP, sup_eq_left]
        refine (inf_le_inf (iSup₂_mono fun μ _ ↦ inf_le_right) inf_le_right).trans ?_
        rw [Module.End.nonnegEigenspaces_def]
        exact hdisj.symm.eq_bot.le.trans bot_le

end Submodule
