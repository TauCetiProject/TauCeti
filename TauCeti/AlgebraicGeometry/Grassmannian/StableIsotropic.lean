/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Finite
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic
public import TauCeti.RingTheory.Grassmannian.StableIsotropic.Field
import TauCeti.LinearAlgebra.BilinearForm.Isotropic

/-!
# The stable isotropic Grassmannian

Let `M` be a module over a finite projective `R`-algebra `E`, with pairing `B` valued in `E`.
The stable isotropic Grassmannian is the closed subscheme of the isotropic Grassmannian
for the projective trace pairing cut out by stability under multiplication by elements
of `E`. No global basis of the coefficient algebra is needed.

For a finite projective étale algebra, its points over an arbitrary algebra `A` are exactly
the `A ⊗[R] E`-submodules isotropic for the extended pairing, with quotient finite locally
free of the specified rank over `A`. Over a field `R`, when `M` is free of rank `2d` over `E`
and `B` is perfect alternating, quotient rank `d * Module.finrank R E` gives the Lagrangian
period variety of Lawrence and Venkatesh. Over any field extension its points are
exactly the free isotropic submodules of rank `d` over the extended étale algebra.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  §6, proof of Proposition 5.3.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Scheme.IdealSheafData

attribute [local instance low] TauCeti.CentralBaseChange.module

namespace Module.Grassmannian

variable {E : Type*} [CommRing E] {M : Type u} [AddCommGroup M] [Module E M]

section Ring

variable (R : Type u) [CommRing R] [Algebra R E] [Module.Finite R E] [Module.Projective R E]
  [Module R M] [IsScalarTower R E M] {k : ℕ}

variable (k) in
/-- The ideal sheaf imposing trace isotropy and stability under the coefficient algebra. -/
noncomputable def schemeStableIsotropicLocus (B : LinearMap.BilinForm E M) :
    (scheme R M k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := M) (k := k) (fun N ↦ N.stableIsotropicLocus B)
    fun f N ↦ stableIsotropicLocus_map f N B

/-- The inverse image along a point is defined by the combined ideal of that point. -/
theorem comap_toSchemeHom_schemeStableIsotropicLocus (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    (schemeStableIsotropicLocus R k B).comap (toSchemeHom N) =
      ofIdealTop ((N.stableIsotropicLocus B).map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  comap_toSchemeHom_schemeIdealLocus (R := R) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B) N

variable (k) in
/-- Inclusion of the ideal of the ambient isotropic Grassmannian. The resulting
`Scheme.IdealSheafData.inclusion` is a closed immersion into that Grassmannian. -/
theorem schemeIsotropicLocus_le_schemeStableIsotropicLocus (B : LinearMap.BilinForm E M) :
    schemeIsotropicLocus k ((Algebra.projectiveTrace R E).compBilinForm B) ≤
      schemeStableIsotropicLocus R k B := by
  refine idealSheafData_le_of_comap_chartι fun x ↦ ?_
  rw [← toSchemeHom_chartHomEquiv_id x, comap_toSchemeHom_schemeIsotropicLocus,
    comap_toSchemeHom_schemeStableIsotropicLocus, ← equivOfIsAffine_symm_apply,
    ← equivOfIsAffine_symm_apply, map_le_map_iff]
  exact Ideal.map_mono (isotropicLocus_le_stableIsotropicLocus _ B)

variable (k) in
/-- With no extra scalars, this is the usual isotropic Grassmannian as a closed subscheme. -/
@[simp]
theorem schemeStableIsotropicLocus_self (B : LinearMap.BilinForm R M) :
    schemeStableIsotropicLocus R k B = schemeIsotropicLocus k B := by
  apply le_antisymm <;> apply idealSheafData_le_of_comap_chartι <;> intro x <;>
    rw [← toSchemeHom_chartHomEquiv_id x, comap_toSchemeHom_schemeIsotropicLocus,
      comap_toSchemeHom_schemeStableIsotropicLocus, stableIsotropicLocus_self]

end Ring

section Etale

variable {R : Type u} [CommRing R] [Algebra R E] [Module.Finite R E] [Module.Projective R E]
  [Algebra.Etale R E] [Module R M] [IsScalarTower R E M] {k : ℕ}

/-- A point factors through the stable isotropic Grassmannian iff its submodule is the
restriction of scalars of an isotropic submodule over the extended étale algebra. -/
theorem schemeStableIsotropicLocus_le_ker_toSchemeHom_iff (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    schemeStableIsotropicLocus R k B ≤ (toSchemeHom N).ker ↔
      ∃ W : Submodule (A ⊗[R] E) (A ⊗[R] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange R A).orthogonal W :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B) N).trans
    (stableIsotropicLocus_eq_bot_iff N B)

variable (R k) in
/-- The stable isotropic Grassmannian represents the isotropic submodules over the
extended étale algebra with quotient locally free of rank `k` over `A`. -/
noncomputable def schemeStableIsotropicLocusHomEquiv (B : LinearMap.BilinForm E M) (A : Type u)
    [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] M; A) //
      ∃ W : Submodule (A ⊗[R] E) (A ⊗[R] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange R A).orthogonal W} ≃
      {h : Spec (.of A) ⟶ (schemeStableIsotropicLocus R k B).subscheme //
        h ≫ (schemeStableIsotropicLocus R k B).subschemeι ≫ toSpec R M k =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (Equiv.subtypeEquivRight fun N ↦ (stableIsotropicLocus_eq_bot_iff N B).symm).trans
    (schemeIdealLocusHomEquiv (R := R) (M := M) (k := k) (fun N ↦ N.stableIsotropicLocus B)
      (fun f N ↦ stableIsotropicLocus_map f N B) A)

/-- Composing with the closed immersion recovers the original point of the Grassmannian. -/
@[reassoc (attr := simp)]
theorem schemeStableIsotropicLocusHomEquiv_apply_comp_subschemeι (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] M; A) //
      ∃ W : Submodule (A ⊗[R] E) (A ⊗[R] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange R A).orthogonal W}) :
    (schemeStableIsotropicLocusHomEquiv R k B A N).val ≫
      (schemeStableIsotropicLocus R k B).subschemeι = toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B)
    ⟨N.val, (stableIsotropicLocus_eq_bot_iff N.val B).mpr N.property⟩

/-- The inverse equivalence classifies the Grassmannian point obtained by composing
the given morphism with the closed immersion. -/
@[simp]
theorem toSchemeHom_schemeStableIsotropicLocusHomEquiv_symm_apply (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ (schemeStableIsotropicLocus R k B).subscheme //
      h ≫ (schemeStableIsotropicLocus R k B).subschemeι ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeStableIsotropicLocusHomEquiv R k B A).symm h).val =
      h.val ≫ (schemeStableIsotropicLocus R k B).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B) h

end Etale

attribute [local instance] Algebra.FormallyUnramified.finite_of_free

variable {K : Type u} [Field K] [Algebra K E] [Algebra.Etale K E]
  [Module K M] [IsScalarTower K E M] {k : ℕ}

variable (K) (L : Type u) [Field L] [Algebra K L] {d : ℕ} {B : LinearMap.BilinForm E M}

/-- The field points of the Lagrangian period variety are the free isotropic submodules
of half rank over the extended étale algebra. -/
noncomputable def schemeStableIsotropicLocusFieldHomEquiv (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) (hk : k = d * finrank K E) :
    {W : Submodule (L ⊗[K] E) (L ⊗[K] M) //
      Nonempty (W ≃ₗ[L ⊗[K] E] (Fin d → L ⊗[K] E)) ∧ W ≤ (B.centralBaseChange K L).orthogonal W} ≃
      {h : Spec (.of L) ⟶ (schemeStableIsotropicLocus K k B).subscheme //
        h ≫ (schemeStableIsotropicLocus K k B).subschemeι ≫
          toSpec K M k = Spec.map (CommRingCat.ofHom (algebraMap K L))} :=
  (restrictScalarsIsotropicEquiv (hB.centralBaseChange K L)
    ((TauCeti.CentralBaseChange.congr L e).trans
      (TauCeti.CentralBaseChange.piRight K L E (Fin (2 * d))))
    (hk.trans (congrArg (d * ·) finrank_baseChange.symm))).trans
    (schemeStableIsotropicLocusHomEquiv K k B L)

/-- The submodule classified by the image of a field point in the Grassmannian is precisely
its restriction of scalars to the field. -/
theorem schemeStableIsotropicLocusFieldHomEquiv_comp_eq_iff (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) (hk : k = d * finrank K E)
    (W : {W : Submodule (L ⊗[K] E) (L ⊗[K] M) //
      Nonempty (W ≃ₗ[L ⊗[K] E] (Fin d → L ⊗[K] E)) ∧ W ≤ (B.centralBaseChange K L).orthogonal W})
    (N : G(k, L ⊗[K] M; L)) :
    (schemeStableIsotropicLocusFieldHomEquiv K L hB e hk W).val ≫
      (schemeStableIsotropicLocus K k B).subschemeι = toSchemeHom N ↔
      W.val.restrictScalars L = N.toSubmodule := by
  rw [schemeStableIsotropicLocusFieldHomEquiv, Equiv.trans_apply,
    schemeStableIsotropicLocusHomEquiv_apply_comp_subschemeι, toSchemeHom_injective.eq_iff]
  exact ⟨fun h ↦ by rw [← h, toSubmodule_restrictScalarsIsotropicEquiv],
    fun h ↦ Grassmannian.ext (by rw [toSubmodule_restrictScalarsIsotropicEquiv, h])⟩

/-- For a symplectic plane over the étale algebra, the field points are all free lines.
Alternation makes the isotropy condition automatic. -/
noncomputable def schemeStableIsotropicLocusLineHomEquiv (halt : B.IsAlt)
    (hB : B.Nondegenerate) (e : M ≃ₗ[E] (Fin 2 → E)) :
    {W : Submodule (L ⊗[K] E) (L ⊗[K] M) // Nonempty (W ≃ₗ[L ⊗[K] E] (Fin 1 → L ⊗[K] E))} ≃
      {h : Spec (.of L) ⟶ (schemeStableIsotropicLocus K (finrank K E) B).subscheme //
        h ≫ (schemeStableIsotropicLocus K (finrank K E) B).subschemeι ≫
          toSpec K M (finrank K E) = Spec.map (CommRingCat.ofHom (algebraMap K L))} :=
  (Equiv.subtypeEquivRight fun _ ↦
    ⟨fun h ↦ ⟨h, (halt.centralBaseChange K L).le_orthogonal_of_linearEquiv_fin_one h.some⟩,
      And.left⟩).trans
    (schemeStableIsotropicLocusFieldHomEquiv K L (d := 1) hB e (one_mul _).symm)

/-- The free line maps to the point whose submodule is the restriction of scalars
of that line. -/
theorem schemeStableIsotropicLocusLineHomEquiv_comp_eq_iff (halt : B.IsAlt)
    (hB : B.Nondegenerate) (e : M ≃ₗ[E] (Fin 2 → E))
    (W : {W : Submodule (L ⊗[K] E) (L ⊗[K] M) // Nonempty (W ≃ₗ[L ⊗[K] E] (Fin 1 → L ⊗[K] E))})
    (N : G(finrank K E, L ⊗[K] M; L)) :
    (schemeStableIsotropicLocusLineHomEquiv K L halt hB e W).val ≫
      (schemeStableIsotropicLocus K (finrank K E) B).subschemeι = toSchemeHom N ↔
      W.val.restrictScalars L = N.toSubmodule := by
  rw [schemeStableIsotropicLocusLineHomEquiv, Equiv.trans_apply,
    schemeStableIsotropicLocusFieldHomEquiv_comp_eq_iff]
  -- The subtype equivalence adds the proof of isotropy without changing the line.
  rfl

end Module.Grassmannian
