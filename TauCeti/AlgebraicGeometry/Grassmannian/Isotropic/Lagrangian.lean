/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Intersection
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Prod
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.FourSubspaces
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Isotropic subspaces meeting a tuple of Lagrangians

For a symplectic space over an arbitrary field, the tuples of at least four
Lagrangians admitting a nonzero isotropic witness to simultaneous half-dimension
bounds form a proper closed subset of the product. Its complement gives the open
condition excluding such witnesses in a product of period varieties.

This adapts Lawrence and Venkatesh's incidence argument and their four explicit
Lagrangians. The isotropy of the witness makes these four factors sufficient.

## References

* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §6, Lemma 6.4 and its proof,
  pp. 33–34.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

universe u

/-- **The simultaneous half-dimension locus is proper and closed.** Over an arbitrary
field the product of `r ≥ 4` Lagrangian Grassmannians has a proper closed subset whose
geometric points are precisely the tuples admitting a nonzero isotropic subspace
meeting each member in at least half the dimension of that subspace. The locus
is empty exactly when the ambient space has dimension zero. -/
theorem exists_isClosed_ne_univ_isotropic_half_dimension {k V : Type u} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {B : LinearMap.BilinForm k V}
    {d r : ℕ} (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hd : 2 * d = finrank k V) (hr : 4 ≤ r) :
    ∃ Z : Set (isotropicProduct B d r).left, IsClosed Z ∧ Z ≠ Set.univ ∧ (Z = ∅ ↔ d = 0) ∧
      ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K],
      ∀ x : Spec (.of K) ⟶ (isotropicProduct B d r).left,
        x ≫ (isotropicProduct B d r).hom = Spec.map (CommRingCat.ofHom (algebraMap k K)) →
      ∀ P : Fin r → G(d, K ⊗[k] V; K), (∀ i, x ≫ isotropicProductπ B d r i = toSchemeHom (P i)) →
      (x (IsLocalRing.closedPoint K) ∈ Z ↔
        ∃ W : Submodule K (K ⊗[k] V), W ≠ ⊥ ∧ W ≤ (B.baseChange K).orthogonal W ∧
          ∀ i, finrank K W ≤ 2 * finrank K ↥(W ⊓ (P i).toSubmodule)) := by
  obtain ⟨Z, hc, h0, hZ⟩ := exists_isClosed_isotropic_half_dimension
    (isotropicProduct B d r).hom (isotropicProductπ B d r) (isotropicProductπ_toSpec B d r)
    B (finrank k V)
  let K := AlgebraicClosure k
  have ha : (B.baseChange K).IsAlt := hB.baseChange
  have hn := hnd.baseChange K
  obtain ⟨m, hm, L, G, hL, hG, h⟩ := ha.exists_four_lagrangians hn
  have hdim := hd.trans (Module.finrank_baseChange (R := K)).symm
  have : m = d := by omega
  subst m
  let a : Fin d → K := Infinite.natEmbedding K ∘ Fin.val
  have hinj : Function.Injective a := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  let T := fun i : Fin r ↦
    if i.val = 0 then L else if i.val = 1 then G 0 else if i.val = 2 then G 1 else G a
  have ht (i : Fin r) : T i = (B.baseChange K).orthogonal (T i) := by
    unfold T
    split_ifs <;> first | exact hL | exact hG _
  have hq (i : Fin r) : finrank K ((K ⊗[k] V) ⧸ T i) = d := by
    have := (LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq hn (ht i).le).mp (ht i)
    have := (T i).finrank_quotient_add_finrank
    omega
  let P := fun i ↦ ofFinrankQuotient (T i) (hq i)
  have hT (i : Fin r) : (P i).toSubmodule = T i := toSubmodule_ofFinrankQuotient (T i) (hq i)
  have hP (i : Fin r) : (P i).toSubmodule ≤ (B.baseChange K).orthogonal (P i).toSubmodule := by
    simpa only [hT i] using (ht i).le
  refine ⟨Z, hc, ?_, ⟨?_, fun he ↦ h0 (by omega)⟩, fun {_} _ _ _ ↦ hZ Module.finrank_baseChange⟩
  · obtain ⟨x, hx, hp⟩ := exists_isotropicProductPoint B d r P hP
    intro he
    obtain ⟨W, hw, hi, hW⟩ := (hZ Module.finrank_baseChange x hx P hp).mp
      (by rw [he]; exact Set.mem_univ _)
    have hW' (i : Fin r) : finrank K W ≤ 2 * finrank K ↥(W ⊓ T i) := by
      rw [← hT i]
      exact hW i
    exact hw (h a hinj W hi (hW' ⟨0, by omega⟩) (hW' ⟨1, by omega⟩)
      (hW' ⟨2, by omega⟩) (hW' ⟨3, by omega⟩))
  · intro he
    by_contra hne
    let i : Fin r := ⟨0, by omega⟩
    obtain ⟨x, hx, hp⟩ := exists_isotropicProductPoint B d r (fun _ ↦ P i) (fun _ ↦ hP i)
    have hm : x (IsLocalRing.closedPoint K) ∈ Z := by
      refine (hZ Module.finrank_baseChange x hx _ hp).mpr ⟨(P i).toSubmodule, ?_, hP i, ?_⟩
      · intro hz
        have hi := (P i).finrank_toSubmodule
        rw [hz, finrank_bot, Module.finrank_baseChange] at hi
        omega
      · intro _
        rw [inf_idem]
        omega
    exact Set.notMem_empty _ (he ▸ hm)

end Module.Grassmannian
