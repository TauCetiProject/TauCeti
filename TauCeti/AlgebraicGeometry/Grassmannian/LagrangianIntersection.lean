/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.IsotropicIntersection
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.FourSubspaces
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Isotropic subspaces meeting a tuple of Lagrangians

For a symplectic space over an arbitrary field, the tuples of at least four
Lagrangians admitting a nonzero isotropic witness to simultaneous half-dimension
bounds form a proper closed subset of the product. This is the incidence locus
in §7.10 of the Mordell–Lawrence–Venkatesh roadmap.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

universe u

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (ω : LinearMap.BilinForm R M) (d r : ℕ)

/-- The product over the base of `r` copies of the isotropic Grassmannian of
quotient rank `d`. In a symplectic space of dimension `2 * d` the factors are
Lagrangian Grassmannians. -/
noncomputable def isotropicProduct : Over (Spec (.of R)) :=
  ∏ᶜ fun _ : Fin r ↦ Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d)

/-- Projection onto a factor followed by the inclusion into the Grassmannian. -/
noncomputable def isotropicProductπ (i : Fin r) :
    (isotropicProduct ω d r).left ⟶ scheme R M d :=
  (Pi.π (fun _ : Fin r ↦ Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d)) i).left ≫
    (schemeIsotropicLocus d ω).subschemeι

@[reassoc (attr := simp)]
theorem isotropicProductπ_toSpec (i : Fin r) :
    isotropicProductπ ω d r i ≫ toSpec R M d = (isotropicProduct ω d r).hom := by
  let Y := fun _ : Fin r ↦ Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d)
  exact (Category.assoc (Pi.π Y i).left _ _).trans (Over.w (Pi.π Y i))

/-- Every tuple of isotropic subspaces of quotient rank `d` over a test
algebra gives a point of the product with the prescribed projections. -/
theorem exists_isotropicProductPoint {A : Type u} [CommRing A] [Algebra R A]
    (P : Fin r → G(d, A ⊗[R] M; A))
    (hP : ∀ i, (P i).toSubmodule ≤ (ω.baseChange A).orthogonal (P i).toSubmodule) :
    ∃ x : Spec (.of A) ⟶ (isotropicProduct ω d r).left,
      x ≫ (isotropicProduct ω d r).hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) ∧
      ∀ i, x ≫ isotropicProductπ ω d r i = toSchemeHom (P i) := by
  let X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  let Y := fun _ : Fin r ↦ Over.mk ((schemeIsotropicLocus d ω).subschemeι ≫ toSpec R M d)
  let Q := fun i ↦ schemeIsotropicLocusHomEquiv d ω A ⟨P i, hP i⟩
  let f : ∀ i, X ⟶ Y i := fun i ↦ Over.homMk (Q i).val (Q i).property
  refine ⟨(Pi.lift f).left, Over.w _, fun i ↦ ?_⟩
  have he : (Pi.lift f).left ≫ (Pi.π Y i).left = (Q i).val :=
    congrArg Over.Hom.left (Pi.lift_comp_π f i)
  exact (Category.assoc (Pi.lift f).left (Pi.π Y i).left _).symm.trans
    ((congrArg (· ≫ (schemeIsotropicLocus d ω).subschemeι) he).trans
      (schemeIsotropicLocusHomEquiv_apply_comp_subschemeι ω ⟨P i, hP i⟩))

section Field

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V} {d : ℕ}

private theorem exists_points_of_eq_orthogonal {ι : Type*} (hnd : B.Nondegenerate)
    (hd : 2 * d = finrank K V) (T : ι → Submodule K V) (ht : ∀ i, T i = B.orthogonal (T i)) :
    ∃ P : ι → G(d, V; K), ∀ i, (P i).toSubmodule = T i := by
  have hq (i : ι) : finrank K (V ⧸ T i) = d := by
    have := (LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq hnd
      (ht i).le).mp (ht i)
    have := (T i).finrank_quotient_add_finrank
    omega
  exact ⟨fun i ↦ ⟨T i, inferInstance, inferInstance, fun q ↦
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := V ⧸ T i)) q).trans (hq i)⟩,
    fun _ ↦ rfl⟩

end Field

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
  obtain ⟨P, hT⟩ := exists_points_of_eq_orthogonal hn hdim T ht
  have hP (i : Fin r) : (P i).toSubmodule ≤ (B.baseChange K).orthogonal (P i).toSubmodule := by
    rw [hT]
    exact (ht i).le
  refine ⟨Z, hc, ?_, ⟨?_, fun he ↦ h0 (by omega)⟩, fun {_} _ _ _ ↦ hZ Module.finrank_baseChange⟩
  · obtain ⟨x, hx, hp⟩ := exists_isotropicProductPoint B d r P hP
    intro he
    obtain ⟨W, hw, hi, hW⟩ := (hZ Module.finrank_baseChange x hx P hp).mp
      (by rw [he]; exact Set.mem_univ _)
    have hW' (i : Fin r) : finrank K W ≤ 2 * finrank K ↥(W ⊓ T i) := by
      rw [← hT]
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
