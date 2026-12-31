/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import TauCeti.Algebra.Lie.Dual
import TauCeti.Algebra.Lie.TracePowerPolynomial
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Integrality of restriction to a diagonalisable subspace

Let `L` be a finite-dimensional Lie algebra over a field `k`, with a nondegenerate invariant
bilinear form `B`, and let a group `K` act on `L` by isometries of `B`. The form identifies `S(L)`
with the algebra of polynomial functions on `L`. If `B` is nondegenerate on a subspace `Q`, then the
map `S(L) → S(Q)` induced by the orthogonal projection `r : L → Q` is, in these terms, the
restriction of functions from `L` to `Q`.

Suppose that some finite-dimensional module `V` of `L`, on which `K` acts compatibly, has a basis of
common eigenvectors of `Q`, and that only `0 ∈ Q` acts by zero. Then `S(Q)` is integral over the
restrictions of the invariants of `L` and `K` (`TauCeti.isIntegral_map_invariants`).

The proof is elementary. The coefficients of the characteristic polynomial of `x` acting on `V` are
invariant functions of `x`. On `Q` this polynomial is `∏ i, (X - χ i)`, where the `χ i` are the
weights of `V`, so every `χ i` is integral over the restricted invariants. The weights span the dual
of `Q`, hence generate the algebra of polynomial functions on `Q`.

For a real reductive Lie algebra with Cartan decomposition `𝔨 ⊕ 𝔭`, this applies to the abelian
subspaces of `𝔭`. It gives the finiteness part of the Chevalley restriction theorem without the
classification of the invariants by a Weyl group.

## References

* Harish-Chandra, *Representations of a semisimple Lie group on a Banach space. I*, Trans. Amer.
  Math. Soc. 75 (1953), 185–243.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

open Module SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace TauCeti

variable {k L V Q κ K : Type*} [Field k] [LieRing L] [LieAlgebra k L]

section Dual

variable [FiniteDimensional k L] [Group K] {Ad : Representation k K L}
  {B : LinearMap.BilinForm k L}

/-- A nondegenerate form invariant under a Lie algebra `L` and a group `K` identifies invariant
polynomial functions on `L` with invariant elements of `S(L)`. -/
theorem map_toDual_symm_mem_invariants (hB : B.Nondegenerate) (hBL : B.lieInvariant L)
    (hBK : Representation.IsInvariantForm Ad B) {p : SymmetricAlgebra k (Dual k L)}
    (hp : p ∈ Ad.dual.symmetricAlgebraInvariants ⊓ lieInvariants k L (Dual k L)) :
    map k ((B.toDual hB).symm : Dual k L →ₗ[k] L) p ∈
      Ad.symmetricAlgebraInvariants ⊓ lieInvariants k L L := by
  refine ⟨Representation.map_mem_symmetricAlgebraInvariants ⟨hBK.toDual_symm_dual_apply hB⟩ hp.1,
    ?_⟩
  have h : (B.toDual hB).symm = ((B.lieModuleEquivDual hB hBL).symm : Dual k L ≃ₗ[k] L) :=
    LinearEquiv.ext fun φ ↦ (LinearEquiv.symm_apply_eq _).2 <| LinearMap.ext fun x ↦
      ((LinearMap.BilinForm.toDual_def hB).trans
        (B.apply_lieModuleEquivDual_symm_apply hB hBL φ x)).symm
  rw [h]
  exact (B.lieModuleEquivDual hB hBL).symm.map_mem_lieInvariants_iff.2 hp.2

end Dual

variable [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  [AddCommGroup Q] [Module k Q]

/-- If the elements of the image of `j : Q → L` act diagonally in the basis `c`, then the generic
action matrix restricted to `Q` is diagonal, with entries the restrictions of the diagonal
coefficients of the action. Restriction is a linear map `f` killing the linear forms which vanish
on `Q`. -/
private theorem map_genericActionMatrix_eq_diagonal [Fintype κ] [DecidableEq κ] (c : Basis κ k V)
    {j : Q →ₗ[k] L} {χ : κ → Q → k} (hc : ∀ q i, ⁅j q, c i⁆ = χ i q • c i)
    {f : Dual k L →ₗ[k] Q} (hf : ∀ φ : Dual k L, φ ∘ₗ j = 0 → f φ = 0) :
    (genericActionMatrix k L c).map (map k f) = .diagonal fun i ↦
      ι k Q (f (c.coord i ∘ₗ LinearMap.applyₗ (c i) ∘ₗ
        (LieModule.toEnd k L V : L →ₗ[k] End k V))) := by
  ext p q
  rw [Matrix.map_apply, genericActionMatrix_apply, map_apply_ι]
  obtain rfl | hpq := eq_or_ne p q
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    ext x
    simp [LinearMap.toMatrix_apply]
  · rw [Matrix.diagonal_apply_ne _ hpq, hf, map_zero]
    ext q'
    simp [LinearMap.toMatrix_apply, hc, hpq.symm]

/-- **Integrality of restriction.** Let `B` be a nondegenerate form on `L`, invariant under `L` and
under the action `Ad` of `K`, and let `r : L → Q` be the orthogonal projection onto a subspace
`j : Q → L`, in the sense that `B (j (r x)) (j q) = B x (j q)`. Suppose that `V` is a module of `L`
with a compatible action `ρ` of `K` and a finite basis `c` in which `j q` acts diagonally with
eigenvalues `χ i q`, and that these vanish simultaneously only for `q = 0`. Then `S(Q)` is integral
over the image under `S(r)` of the elements of `S(L)` invariant under `K` and `L`. -/
theorem isIntegral_map_invariants [FiniteDimensional k L] [Finite κ] [Group K]
    {Ad : Representation k K L} {ρ : Representation k K V}
    (hρ : ∀ g x v, ρ g ⁅x, v⁆ = ⁅Ad g x, ρ g v⁆) {B : LinearMap.BilinForm k L}
    (hB : B.Nondegenerate) (hBL : B.lieInvariant L) (hBK : Representation.IsInvariantForm Ad B)
    {j : Q →ₗ[k] L} {r : L →ₗ[k] Q} (hr : ∀ x q, B (j (r x)) (j q) = B x (j q))
    (c : Basis κ k V) (χ : κ → Q → k) (hc : ∀ q i, ⁅j q, c i⁆ = χ i q • c i)
    (hχ : ∀ q, (∀ i, χ i q = 0) → q = 0) :
    Algebra.IsIntegral ((Ad.symmetricAlgebraInvariants ⊓ lieInvariants k L L).map (map k r))
      (SymmetricAlgebra k Q) := by
  classical
  have := Fintype.ofFinite κ
  -- `f φ` represents the restriction to `Q` of the linear form `φ` on `L`.
  let f : Dual k L →ₗ[k] Q := r ∘ₗ ((B.toDual hB).symm : Dual k L →ₗ[k] L)
  have hf (φ : Dual k L) (q : Q) : B (j (f φ)) (j q) = φ (j q) :=
    (hr _ q).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) φ (j q))
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun q h ↦ hχ q fun i ↦ by
    simpa [h, c.ne_zero i] using (hc q i).symm
  have : FiniteDimensional k Q := .of_injective j hj
  have hBQ : LinearMap.BilinForm.Nondegenerate (B.compl₁₂ j j) :=
    .ofSeparatingRight fun q h ↦ hj <| by
      rw [map_zero]
      exact hB.2 _ fun x ↦ (hr x q).symm.trans (h (r x))
  let φ (i : κ) : Dual k L :=
    c.coord i ∘ₗ LinearMap.applyₗ (c i) ∘ₗ (LieModule.toEnd k L V : L →ₗ[k] End k V)
  have hN : (genericActionMatrix k L c).map (map k f) = .diagonal fun i ↦ ι k Q (f (φ i)) :=
    map_genericActionMatrix_eq_diagonal c hc fun φ hφ ↦
      hBQ.1 _ fun q ↦ (hf φ q).trans congr($hφ q)
  refine isIntegral_of_span_eq_top _ (s := Set.range fun i ↦ f (φ i)) ?_ ?_
  · -- The weights separate the points of `Q`.
    by_contra hne
    obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    obtain ⟨q, rfl⟩ := (LinearMap.BilinForm.toDual _
      (LinearMap.flip_nondegenerate.2 hBQ)).surjective ψ
    refine hψ ?_
    rw [hχ q fun i ↦ ?_, map_zero]
    have hφ : φ i (j q) = χ i q := by simp [φ, hc]
    rw [← hφ, ← hf]
    simpa [LinearMap.BilinForm.toDual_def] using (Submodule.eq_bot_iff _).1 hψ' _
      (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩))
  · -- Each weight is a root of the restricted characteristic polynomial.
    rintro _ ⟨i, rfl⟩
    refine .of_aeval_monic_of_isIntegral_coeff
      ((genericActionMatrix k L c).map (map k f)).charpoly_monic ?_ ?_ fun n ↦ ?_
    · rw [Matrix.charpoly_natDegree_eq_dim]
      exact (Fintype.card_pos_iff.2 ⟨i⟩).ne'
    · rw [hN, Matrix.charpoly_diagonal, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
      exact isIntegral_zero
    · have h := map_toDual_symm_mem_invariants hB hBL hBK
        ⟨charpoly_coeff_genericActionMatrix_mem_symmetricAlgebraInvariants hρ c n,
          charpoly_coeff_genericActionMatrix_mem_lieInvariants k L c n⟩
      rw [← AlgHom.coe_toRingHom, Matrix.charpoly_map, Polynomial.coeff_map]
      exact isIntegral_algebraMap (x := (⟨_, _, h, AlgHom.congr_fun (map_comp_map ..) _⟩ :
        (Ad.symmetricAlgebraInvariants ⊓ lieInvariants k L L).map (map k r)))

end TauCeti
