/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Projectivization.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Extension
import Mathlib.LinearAlgebra.Center

/-!
# Linear group actions on projective space

For a group `G` acting `K`-linearly on a module `V` over a division ring `K`, an element sending a
nonzero vector `x` to a scalar multiple of a nonzero vector `y` sends `[x]` to `[y]`
(`TauCeti.Projectivization.smul_mk_eq_mk_of_smul_eq_smul`, and
`TauCeti.Projectivization.smul_eq_of_smul_rep_eq_smul` for the chosen representatives of two
points).

Over a field, an element of a group acting linearly on a vector space fixes every projective point
iff its linear action is scalar (`TauCeti.Projectivization.forall_smul_eq_iff_exists_smul`). This
criterion identifies the kernel of projective actions of matrix subgroups without any
finite-dimensionality assumption.

The argument generalizes the scalarity step in Mathlib's `Projectivization.SL_mulAction_ker`,
using `LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent`.

Over a field, the stabilizer of the point `[w]` is the subgroup of the elements that have `w` as an
eigenvector (`Projectivization.stabilizer_mk_eq_eigenSubgroup`).

Moving a line by a group element and then by a semilinear equivalence `f` is moving it by the
composite of the linear action of that element with `f` (`LinearEquiv.mapProjectivization_smul`),
and likewise for the map induced by an injective semilinear map
(`Projectivization.map_smul_eq_map_comp`).

A matrix of determinant one moves a point of `ℙ K (ι → K)` in the same way whether it is regarded
as an element of `SL(ι, K)` or of `GL(ι, K)`
(`Matrix.SpecialLinearGroup.toGL_smul_projectivization`).
-/

public section

open scoped LinearAlgebra.Projectivization

open Projectivization

namespace LinearEquiv

variable {G K L V W : Type*} [Group G] [DivisionRing K] [DivisionRing L] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module L W] [DistribMulAction G V] [SMulCommClass G K V]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- Moving a line by `g` and then by a semilinear equivalence `f` is moving it by the composite of
the linear action of `g` with `f`. -/
theorem mapProjectivization_smul (f : V ≃ₛₗ[σ] W) (g : G) (x : ℙ K V) :
    mapProjectivization f (g • x) =
      mapProjectivization ((DistribMulAction.toLinearEquiv K V g).trans f) x := by
  induction x using ind with | h v hv => simp [smul_mk]

end LinearEquiv

namespace Projectivization

variable {G K L V W : Type*} [Group G] [DivisionRing K] [DivisionRing L] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module L W] [DistribMulAction G V] [SMulCommClass G K V]
  {σ : K →+* L}

/-- Moving a line by `g` and then mapping it by an injective semilinear map `f` is mapping it by the
composite of the linear action of `g` with `f`. -/
theorem map_smul_eq_map_comp (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (g : G) (x : ℙ K V) :
    map f hf (g • x) = map (f.comp (DistribMulAction.toLinearEquiv K V g).toLinearMap)
      (hf.comp (DistribMulAction.toLinearEquiv K V g).injective) x := by
  induction x using ind with | h v hv => simp [smul_mk, map_mk]

/-- The stabilizer of the line through `w` consists of the elements that have `w` as an
eigenvector. -/
theorem stabilizer_mk_eq_eigenSubgroup {F U : Type*} [Field F] [AddCommGroup U] [Module F U]
    [DistribMulAction G U] [SMulCommClass G F U] {w : U} (hw : w ≠ 0) :
    MulAction.stabilizer G (mk F w hw) =
      (Representation.ofDistribMulAction F G U).eigenSubgroup w := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_mk, mk_eq_mk_iff',
    Representation.mem_eigenSubgroup_iff_exists_smul]
  simp only [Representation.ofDistribMulAction_apply_apply, eq_comm]

end Projectivization

namespace TauCeti.Projectivization

/-- A linear group element sending `x` to a scalar multiple of `y` sends the projective point of
`x` to that of `y`. Because `g` is invertible and `x ≠ 0`, `g • x = c • y` already forces
`c ≠ 0`. -/
theorem smul_mk_eq_mk_of_smul_eq_smul {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [DistribMulAction G V] [SMulCommClass G K V] {g : G}
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) {c : K} (h : g • x = c • y) :
    g • mk K x hx = mk K y hy := by
  rw [smul_mk, mk_eq_mk_iff']
  exact ⟨c, h.symm⟩

/-- A linear group element sending the chosen representative of a point `p` to a scalar multiple
of the chosen representative of a point `q` sends `p` to `q`. -/
theorem smul_eq_of_smul_rep_eq_smul {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [DistribMulAction G V] [SMulCommClass G K V] {g : G}
    {p q : ℙ K V} {c : K} (h : g • p.rep = c • q.rep) : g • p = q := by
  rw [← p.mk_rep, ← q.mk_rep]
  exact smul_mk_eq_mk_of_smul_eq_smul _ _ h

variable {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [DistribMulAction G V] [SMulCommClass G K V]

/-- A linear group element fixes every line if and only if it acts by a single scalar on the
whole vector space. The statement also allows the zero vector space. -/
theorem forall_smul_eq_iff_exists_smul (g : G) :
    (∀ p : ℙ K V, g • p = p) ↔ ∃ c : K, ∀ v : V, g • v = c • v := by
  constructor
  · intro hg
    let f : V →ₗ[K] V := DistribMulAction.toModuleEnd K V g
    obtain ⟨c, hc⟩ := f.exists_eq_smul_id_of_forall_notLinearIndependent fun v ↦ by
      by_cases hv : v = 0
      · simp [hv, linearIndependent_fin2]
      · simpa [LinearIndependent.pair_iff' hv, mk_eq_mk_iff'] using! hg (mk K v hv)
    exact ⟨c, fun v ↦ by simpa [f] using DFunLike.congr_fun hc v⟩
  · rintro ⟨c, hc⟩ p
    induction p using Projectivization.ind with | _ v hv =>
    rw [smul_mk, mk_eq_mk_iff']
    exact ⟨c, (hc v).symm⟩

end TauCeti.Projectivization

namespace Matrix.SpecialLinearGroup

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- An element of `SL(ι, K)` moves the points of `ℙ K (ι → K)` as its image in `GL(ι, K)` does. -/
@[simp]
theorem toGL_smul_projectivization (g : SpecialLinearGroup ι K) (x : ℙ K (ι → K)) :
    toGL g • x = g • x := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [smul_mk, smul_mk]
    exact mk_eq_mk_of_eq (by rw [Units.smul_def, SpecialLinearGroup.smul_def, coe_GL_coe_matrix])

end Matrix.SpecialLinearGroup
