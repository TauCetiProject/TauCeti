/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic
public import TauCeti.RingTheory.Grassmannian.StableIsotropicField

/-!
# The stable isotropic Grassmannian

Let `M` be a module over a commutative `R`-algebra `E`, with pairing `B` valued in `E`.
The stable isotropic Grassmannian is the closed subscheme of the isotropic Grassmannian
for the trace pairing cut out by stability under multiplication by elements of `E`.

For an étale algebra over a field, its points over an arbitrary algebra `A` are exactly
the `A ⊗[R] E`-submodules isotropic for the extended pairing, with quotient finite locally
free of the specified rank over `A`. When `M` is free of rank `2d` over `E` and `B` is
perfect alternating, taking quotient rank `d * Module.finrank R E` gives the Lagrangian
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

variable (R : Type u) [CommRing R] [Algebra R E] [Module R M] [IsScalarTower R E M] {k : ℕ}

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
    schemeIsotropicLocus k ((Algebra.trace R E).compBilinForm B) ≤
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

variable {K : Type u} [Field K] [Algebra K E] [Algebra.Etale K E]
  [Module K M] [IsScalarTower K E M] {k : ℕ}

/-- A point factors through the stable isotropic Grassmannian iff its submodule is the
restriction of scalars of an isotropic submodule over the extended étale algebra. -/
theorem schemeStableIsotropicLocus_le_ker_toSchemeHom_iff (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra K A] (N : G(k, A ⊗[K] M; A)) :
    schemeStableIsotropicLocus K k B ≤ (toSchemeHom N).ker ↔
      ∃ W : Submodule (A ⊗[K] E) (A ⊗[K] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange K A).orthogonal W :=
  (schemeIdealLocus_le_ker_toSchemeHom_iff (R := K) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B) N).trans
    (stableIsotropicLocus_eq_bot_iff N B)

variable (K k) in
/-- The stable isotropic Grassmannian represents the isotropic submodules over the
extended étale algebra with quotient locally free of rank `k` over `A`. -/
noncomputable def schemeStableIsotropicLocusHomEquiv (B : LinearMap.BilinForm E M) (A : Type u)
    [CommRing A] [Algebra K A] :
    {N : G(k, A ⊗[K] M; A) //
      ∃ W : Submodule (A ⊗[K] E) (A ⊗[K] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange K A).orthogonal W} ≃
      {h : Spec (.of A) ⟶ (schemeStableIsotropicLocus K k B).subscheme //
        h ≫ (schemeStableIsotropicLocus K k B).subschemeι ≫ toSpec K M k =
          Spec.map (CommRingCat.ofHom (algebraMap K A))} :=
  (Equiv.subtypeEquivRight fun N ↦ (stableIsotropicLocus_eq_bot_iff N B).symm).trans
    (schemeIdealLocusHomEquiv (R := K) (M := M) (k := k) (fun N ↦ N.stableIsotropicLocus B)
      (fun f N ↦ stableIsotropicLocus_map f N B) A)

/-- Composing with the closed immersion recovers the original point of the Grassmannian. -/
@[reassoc (attr := simp)]
theorem schemeStableIsotropicLocusHomEquiv_apply_comp_subschemeι (B : LinearMap.BilinForm E M)
    {A : Type u} [CommRing A] [Algebra K A]
    (N : {N : G(k, A ⊗[K] M; A) //
      ∃ W : Submodule (A ⊗[K] E) (A ⊗[K] M), W.restrictScalars A = N.toSubmodule ∧
        W ≤ (B.centralBaseChange K A).orthogonal W}) :
    (schemeStableIsotropicLocusHomEquiv K k B A N).val ≫
      (schemeStableIsotropicLocus K k B).subschemeι = toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := K) (M := M) (k := k)
    (fun N ↦ N.stableIsotropicLocus B) (fun f N ↦ stableIsotropicLocus_map f N B)
    ⟨N.val, (stableIsotropicLocus_eq_bot_iff N.val B).mpr N.property⟩

variable (K) (L : Type u) [Field L] [Algebra K L] {d : ℕ} {B : LinearMap.BilinForm E M}

/-- The field points of the Lagrangian period variety are the free isotropic submodules
of half rank over the extended étale algebra. -/
noncomputable def schemeStableIsotropicLocusFieldHomEquiv (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) :
    {W : Submodule (L ⊗[K] E) (L ⊗[K] M) //
      Nonempty (W ≃ₗ[L ⊗[K] E] (Fin d → L ⊗[K] E)) ∧ W ≤ (B.centralBaseChange K L).orthogonal W} ≃
      {h : Spec (.of L) ⟶ (schemeStableIsotropicLocus K (d * finrank K E) B).subscheme //
        h ≫ (schemeStableIsotropicLocus K (d * finrank K E) B).subschemeι ≫
          toSpec K M (d * finrank K E) = Spec.map (CommRingCat.ofHom (algebraMap K L))} :=
  (restrictScalarsIsotropicEquiv (hB.centralBaseChange K L)
    ((TauCeti.CentralBaseChange.congr L e).trans
      (TauCeti.CentralBaseChange.piRight K L E (Fin (2 * d))))
    (congrArg (d * ·) finrank_baseChange.symm)).trans
    (schemeStableIsotropicLocusHomEquiv K (d * finrank K E) B L)

/-- The submodule classified by the image of a field point in the Grassmannian is precisely
its restriction of scalars to the field. -/
theorem schemeStableIsotropicLocusFieldHomEquiv_comp_eq_iff (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E))
    (W : {W : Submodule (L ⊗[K] E) (L ⊗[K] M) //
      Nonempty (W ≃ₗ[L ⊗[K] E] (Fin d → L ⊗[K] E)) ∧ W ≤ (B.centralBaseChange K L).orthogonal W})
    (N : G(d * finrank K E, L ⊗[K] M; L)) :
    (schemeStableIsotropicLocusFieldHomEquiv K L hB e W).val ≫
      (schemeStableIsotropicLocus K (d * finrank K E) B).subschemeι = toSchemeHom N ↔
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
          toSpec K M (finrank K E) = Spec.map (CommRingCat.ofHom (algebraMap K L))} := by
  have g := schemeStableIsotropicLocusFieldHomEquiv K L (d := 1) hB e
  rw [one_mul] at g
  refine (Equiv.subtypeEquivRight fun W ↦ ?_).trans g
  refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
  obtain ⟨f⟩ := h
  let v : W := f.symm 1
  have hv (x : L ⊗[K] M) (hx : x ∈ W) : ∃ t : L ⊗[K] E, x = t • v.val := by
    let t := f ⟨x, hx⟩ 0
    refine ⟨t, congrArg Subtype.val (show (⟨x, hx⟩ : W) = t • v from ?_)⟩
    apply f.injective
    ext i
    rw [map_smul, show f v = 1 from f.apply_symm_apply _, Fin.eq_zero i]
    simp [t]
  intro x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy
  obtain ⟨a, rfl⟩ := hv x hx
  obtain ⟨b, rfl⟩ := hv y hy
  simp [(halt.centralBaseChange K L).self_eq_zero v.val]

end Module.Grassmannian
