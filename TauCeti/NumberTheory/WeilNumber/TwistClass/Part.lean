/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.RootsFactor
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.NumberTheory.WeilNumber.TwistClass.Basic
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition

import TauCeti.LinearAlgebra.Charpoly.Inverse

/-!
# The twist parts of an endomorphism

Let `K` be a field of characteristic zero, `q` a real number, and `F` an endomorphism of a
finite-dimensional `K`-vector space `V`. For a twist class `c : TauCeti.TwistClass K q`, the *twist
part* `TauCeti.twistPart q c F` is the part of `V` on which the eigenvalues of `F` have class `c`,
that is, the sum of the maximal generalized eigenspaces of `F` at these eigenvalues. If `F` is
invertible and its characteristic polynomial splits, `V` is the internal direct sum of the twist
parts of `F`.

If `q > 1` and the characteristic polynomial of `F` splits, the twist part of the trivial class is
the sum of the weight parts of `F` (`TauCeti.iSup_weightPart_eq_twistPart_one`). For a field
embedding `ι` of `K` into `ℂ`, the decomposition into twist parts refines the grouping of the
`ι`-weight parts by the classes of their weights modulo `ℤ`
(`TauCeti.twistPart_le_iSup_iotaWeightPart`).

## Main definitions

* `TauCeti.twistPart q c F`: the part of `F` of twist class `c`.

## Main results

* `TauCeti.twistPart_eq_iSup_maxGenEigenspace`: the twist part as a sum of generalized eigenspaces.
* `TauCeti.isInternal_twistPart`: the decomposition of the space into twist parts.
* `TauCeti.le_twistPart_iff`: the subspaces contained in a twist part.
* `Module.End.HasEigenvector.mem_twistPart_iff`: the eigenvectors in a twist part.
* `TauCeti.twistPart_smul`, `TauCeti.twistPart_pow`: the twist parts of a scalar multiple `b • F`
  and of a power `F ^ d`.
* `LinearMap.map_twistPart_le`: equivariant maps preserve twist parts.
* `TauCeti.map₂_mk_twistPart_le`: the tensor product of the parts of classes `c` and `c'` lies in
  the part of class `c * c'`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2.
* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Corollaire VII.8.
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {c : TwistClass K q} {F : End K V}

open scoped Classical in
/-- The *twist part* of class `c` of an endomorphism `F`, relative to `q`: the kernel of `P(F)`,
where `P` is the product of the linear factors `X - α` over the characteristic roots `α` of `F` in
`K` of twist class `c`, with multiplicity. It is the sum of the maximal generalized eigenspaces of
`F` at its eigenvalues of twist class `c` (`TauCeti.twistPart_eq_iSup_maxGenEigenspace`). -/
noncomputable def twistPart (q : ℝ) (c : TwistClass K q) (F : End K V) : Submodule K V :=
  LinearMap.ker (aeval F (rootsFactor (HasTwistClass q c) F.charpoly))

open scoped Classical in
/-- A vector lies in the twist part of class `c` exactly when it is killed by the product of the
factors `F - α` over the characteristic roots `α` of class `c`, with multiplicity. -/
theorem mem_twistPart {x : V} :
    x ∈ twistPart q c F ↔ aeval F (rootsFactor (HasTwistClass q c) F.charpoly) x = 0 :=
  LinearMap.mem_ker

/-- The twist parts of `F` are `F`-stable. -/
theorem twistPart_le_comap : twistPart q c F ≤ (twistPart q c F).comap F :=
  Module.End.mapsTo_ker_aeval F _

open scoped Classical in
/-- The characteristic polynomial of the restriction of `F` to its twist part of class `c` is the
product of the linear factors `X - α` over the characteristic roots `α` of `F` of class `c`, with
multiplicity. -/
@[simp]
theorem charpoly_restrict_twistPart :
    (F.restrict (twistPart_le_comap (q := q) (c := c))).charpoly =
      rootsFactor (HasTwistClass q c) F.charpoly :=
  Module.End.charpoly_restrict_ker_aeval_rootsFactor

/-- Every eigenvalue of the restriction of `F` to its twist part of class `c` has class `c`. -/
theorem hasTwistClass_of_mem_roots_charpoly_restrict_twistPart {α : K}
    (hα : α ∈ (F.restrict (twistPart_le_comap (q := q) (c := c))).charpoly.roots) :
    HasTwistClass q c α := by
  classical
  rw [charpoly_restrict_twistPart, roots_rootsFactor] at hα
  exact (Multiset.mem_filter.1 hα).2

/-- The dimension of the twist part of class `c` is the number of characteristic roots of `F` in `K`
of class `c`, counted with multiplicity. -/
@[simp]
theorem finrank_twistPart [DecidablePred (HasTwistClass q c)] :
    finrank K (twistPart q c F) = F.charpoly.roots.countP (HasTwistClass q c) := by
  rw [twistPart]
  convert Module.End.finrank_ker_aeval_rootsFactor

/-- The twist part of class `c` is zero exactly when no characteristic root of `F` in `K` has
class `c`. -/
theorem twistPart_eq_bot_iff :
    twistPart q c F = ⊥ ↔ ∀ α ∈ F.charpoly.roots, ¬HasTwistClass q c α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_bot_iff

/-- The twist part of class `c` is the whole space exactly when the characteristic polynomial of `F`
splits and all its roots have class `c`. -/
theorem twistPart_eq_top_iff :
    twistPart q c F = ⊤ ↔ F.charpoly.Splits ∧ ∀ α ∈ F.charpoly.roots, HasTwistClass q c α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_top_iff_splits_and

/-- An eigenvector of `F` lies in the twist part of class `c` exactly when its eigenvalue has
class `c`. -/
theorem _root_.Module.End.HasEigenvector.mem_twistPart_iff {α : K} {x : V}
    (hx : F.HasEigenvector α x) : x ∈ twistPart q c F ↔ HasTwistClass q c α := by
  classical exact hx.mem_ker_aeval_rootsFactor_iff

/-- The twist part of class `c` is the sum of the maximal generalized eigenspaces of `F` at the
eigenvalues of class `c`. -/
theorem twistPart_eq_iSup_maxGenEigenspace :
    twistPart q c F = ⨆ (α : K) (_ : HasTwistClass q c α), F.maxGenEigenspace α := by
  classical exact Module.End.ker_aeval_rootsFactor_eq_iSup_maxGenEigenspace

/-- An `F`-stable subspace `U` lies in the twist part of class `c` exactly when the characteristic
polynomial of `F` on `U` splits and all its roots have class `c`. -/
theorem le_twistPart_iff {U : Submodule K V} (hU : U ≤ U.comap F) :
    U ≤ twistPart q c F ↔ (F.restrict hU).charpoly.Splits ∧
      ∀ α ∈ (F.restrict hU).charpoly.roots, HasTwistClass q c α := by
  classical exact Module.End.le_ker_aeval_rootsFactor_iff hU

/-- If `b` has twist class `c`, the twist part of `b • F` of class `c * c'` is that of `F` of
class `c'`. -/
theorem twistPart_smul {c' : TwistClass K q} {b : K} (hb : HasTwistClass q c b) :
    twistPart q (c * c') (b • F) = twistPart q c' F := by
  classical exact Module.End.ker_aeval_rootsFactor_smul hb.ne_zero fun _ ↦ hb.mul_left_iff

/-- If the characteristic polynomial of `F` splits and `d ≠ 0`, the twist part of `F ^ d` relative
to `q ^ d` of the class `TwistClass.powHom d c` is the twist part of `F` relative to `q` of
class `c`. -/
theorem twistPart_pow (hs : F.charpoly.Splits) {d : ℕ} (hd : d ≠ 0) :
    twistPart (q ^ d) (TwistClass.powHom d c) (F ^ d) = twistPart q c F := by
  classical exact Module.End.ker_aeval_rootsFactor_pow hs fun _ ↦ hasTwistClass_pow_iff hd

/-! ### The decomposition -/

/-- The twist parts of an endomorphism are independent. -/
theorem iSupIndep_twistPart : iSupIndep fun c : TwistClass K q ↦ twistPart q c F := by
  classical
  exact Module.End.iSupIndep_ker_aeval_rootsFactor fun _ _ h _ _ hc hc' ↦ h (hc.unique hc')

/-- If `F` is invertible and its characteristic polynomial splits, its twist parts span the
space. -/
theorem iSup_twistPart_eq_top (hF : IsUnit F) (hs : F.charpoly.Splits) :
    ⨆ c : TwistClass K q, twistPart q c F = ⊤ := by
  classical
  have h0 : (0 : K) ∉ F.charpoly.roots := by
    simpa using LinearMap.zero_notMem_aroots_charpoly hF K
  exact Module.End.iSup_ker_aeval_rootsFactor_eq_top hs fun α hα ↦
    exists_hasTwistClass q fun h ↦ h0 (h ▸ hα)

open scoped Classical in
/-- **Decomposition by twist classes.** If `F` is invertible and its characteristic polynomial
splits, the space is the internal direct sum of the twist parts of `F`. -/
theorem isInternal_twistPart (hF : IsUnit F) (hs : F.charpoly.Splits) :
    DirectSum.IsInternal fun c : TwistClass K q ↦ twistPart q c F :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_twistPart
    (iSup_twistPart_eq_top hF hs)

/-! ### Functoriality and tensor products -/

section Functoriality

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- A linear map intertwining `F` and `G` carries the twist part of `F` of class `c` into that
of `G`. -/
theorem _root_.LinearMap.map_twistPart_le (u : V →ₗ[K] W) {F : End K V} {G : End K W}
    (hu : G ∘ₗ u = u ∘ₗ F) : (twistPart q c F).map u ≤ twistPart q c G := by
  classical exact u.map_ker_aeval_rootsFactor_le hu

/-- The tensor product of the twist part of `F` of class `c` and the twist part of `G` of class `c'`
lies in the twist part of `F ⊗ G` of class `c * c'`. -/
theorem map₂_mk_twistPart_le {G : End K W} {c' : TwistClass K q} :
    Submodule.map₂ (TensorProduct.mk K V W) (twistPart q c F) (twistPart q c' G) ≤
      twistPart q (c * c') (TensorProduct.map F G) := by
  classical exact Module.End.map₂_mk_ker_aeval_rootsFactor_le fun _ _ ↦ HasTwistClass.mul

end Functoriality

/-! ### Comparison with weights -/

/-- For `q > 1`, if the characteristic polynomial of `F` splits, the twist part of the trivial class
is the sum of the weight parts of `F`. -/
theorem iSup_weightPart_eq_twistPart_one (hq : 1 < q) (hs : F.charpoly.Splits) :
    ⨆ n : ℤ, weightPart q n F = twistPart q (1 : TwistClass K q) F := by
  simp only [twistPart_eq_iSup_maxGenEigenspace, weightPart_eq_iSup_maxGenEigenspace hs,
    hasTwistClass_one_iff hq, iSup_exists]
  exact iSup_comm

/-- For `q > 1`, the twist part of the trivial class is the whole space exactly when `F` is mixed
and its characteristic polynomial splits. -/
theorem twistPart_one_eq_top_iff (hq : 1 < q) :
    twistPart q (1 : TwistClass K q) F = ⊤ ↔ F.charpoly.Splits ∧ IsMixed q F := by
  rw [twistPart_eq_top_iff]
  refine and_congr_right fun hs ↦ ?_
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure K), aroots_def, hs.roots_map,
    Multiset.forall_mem_map_iff]
  simp only [isWeilNumber_map_iff, hasTwistClass_one_iff hq]

/-- **The twist parts refine the `ι`-weight parts modulo `ℤ`.** Let `ι` be an embedding of `K` into
`ℂ`, and let `β` be the `ι`-weight of an element `b` of twist class `c`. Then the twist part of
class `c` lies in the sum of the `ι`-weight parts of weights in `β + ℤ`. -/
theorem twistPart_le_iSup_iotaWeightPart (ι : K →+* ℂ) {β : ℝ} {b : K}
    (hb : HasTwistClass q c b) (hβ : IsIotaPure ι q β b) :
    twistPart q c F ≤ ⨆ n : ℤ, iotaWeightPart ι q (β + n) F := by
  rw [twistPart_eq_iSup_maxGenEigenspace]
  refine iSup₂_le fun α hα ↦ ?_
  obtain ⟨n, hn⟩ := hb.exists_isIotaPure ι hβ hα
  refine le_iSup_of_le n ?_
  rw [iotaWeightPart_eq_iSup_maxGenEigenspace]
  exact le_iSup₂_of_le α hn le_rfl

end TauCeti
