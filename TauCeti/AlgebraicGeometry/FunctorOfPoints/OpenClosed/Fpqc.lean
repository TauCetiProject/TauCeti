/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
public import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Closed subfunctors and the fpqc topology

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. Membership of a point in a
closed subfunctor of `F` is local for the fpqc topology, since a faithfully flat ring map is
injective. Hence a closed subfunctor of an fpqc sheaf is an fpqc sheaf, and the same holds for every
coarser topology.

Conversely, closedness of an fpqc subsheaf of a separated presheaf can be tested on faithfully flat
covers. This is used for fpqc quotients such as the loop Grassmannian `LG/L⁺G`, whose points have
explicit representatives only over a cover. The equations of the subfunctor in terms of such a
representative descend.

## Main results

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.isSheaf_of_le`: a closed subfunctor of a sheaf for the
  fpqc topology, or for a coarser topology, is a sheaf.
* `TauCeti.FunctorOfPoints.isClosedSubfunctor_of_isSheaf_of_exists_faithfullyFlat`: an fpqc subsheaf
  is closed if it is cut out by an ideal at every point after a faithfully flat extension.

## References

* [Stacks Project, Tag 023F](https://stacks.math.columbia.edu/tag/023F): descent for modules, here
  for ideals.
-/

public section

open CategoryTheory Opposite TensorProduct

universe u w

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type w}

/-- Membership in a closed subfunctor is local for the fpqc topology. -/
theorem IsClosedSubfunctor.mem_of_sieveOfSection_mem_fpqcTopology {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) {A : CommAlgCat.{u} R} {x : F.obj (op (op A))}
    (hx : G.sieveOfSection x ∈ fpqcTopology R (op A)) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  obtain ⟨n, B, f, hf, hx⟩ := mem_fpqcTopology_iff.1 hx
  have := (hI A (𝟙 A)).2 fun a ha ↦ hf.injective <| funext fun i ↦ by
    simpa using (hI _ _).1 ((G.mem_sieveOfSection_iff x _).1 (hx i)) a ha
  simpa using this

/-- For a topology `J` coarser than the fpqc topology, a closed subfunctor of a `J`-sheaf is a
`J`-sheaf. -/
theorem IsClosedSubfunctor.isSheaf_of_le {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
    (hJ : J ≤ fpqcTopology R) {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    (hF : Presieve.IsSheaf J F) : Presieve.IsSheaf J G.toFunctor :=
  (G.isSheaf_iff hF).2 fun _ _ hs ↦ hG.mem_of_sieveOfSection_mem_fpqcTopology (hJ _ hs)

/-- **Closedness is local for the fpqc topology.** Let `F` be a presheaf which is separated for
the fpqc topology, and `G` a subfunctor of `F` which is an fpqc sheaf. Suppose that every point
`x ∈ F(A)` has a faithfully flat `A`-algebra `B` with an ideal `J` that cuts out where the image of
`x` in `F(B)` lies in `G`. Then `G` is a closed subfunctor of `F`. -/
theorem isClosedSubfunctor_of_isSheaf_of_exists_faithfullyFlat {G : Subfunctor F}
    (hF : Presieve.IsSeparated (fpqcTopology R) F)
    (hG : Presieve.IsSheaf (fpqcTopology R) G.toFunctor)
    (h : ∀ (A : CommAlgCat.{u} R) (x : F.obj (op (op A))), ∃ (B : CommAlgCat.{u} R) (φ : A ⟶ B),
      φ.hom.toRingHom.FaithfullyFlat ∧ ∃ J : Ideal B, ∀ (C : CommAlgCat.{u} R) (ψ : B ⟶ C),
        F.map ψ.op.op (F.map φ.op.op x) ∈ G.obj (op (op C)) ↔ ∀ b ∈ J, ψ.hom b = 0) :
    IsClosedSubfunctor G := by
  refine (isClosedSubfunctor_iff G).2 fun A x ↦ ?_
  obtain ⟨B, φ, hφ, J, hJ⟩ := h A x
  simp_rw [← Functor.map_comp_apply, ← op_comp] at hJ
  -- By definition `φ` is the algebra map of `B` over `A`.
  let : Algebra A B := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (φ.hom.commutes r).symm
  have : Module.FaithfullyFlat A B := hφ
  -- The ideal `J` descends to `A`, because its two extensions to `B ⊗[A] B` cut out the same
  -- condition.
  have hdesc : (J.comap (algebraMap A B)).map (algebraMap A B) = J := by
    refine le_antisymm Ideal.map_comap_le ?_
    rw [Ideal.map_comap_algebraMap_eq_of_flat]
    intro b hb
    let K := J.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)
    let q : B ⊗[A] B →ₐ[R] (B ⊗[A] B) ⧸ K := Ideal.Quotient.mkₐ R K
    let ψ₁ : B ⟶ of R ((B ⊗[A] B) ⧸ K) := ofHom (q.comp Algebra.TensorProduct.includeLeft)
    let ψ₂ : B ⟶ of R ((B ⊗[A] B) ⧸ K) :=
      ofHom (q.comp (Algebra.TensorProduct.includeRight.restrictScalars R))
    -- The two sides are the classes of the images of `a` in `B ⊗[A] B` through the two factors.
    have hψ : φ ≫ ψ₁ = φ ≫ ψ₂ := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
      congrArg q (Algebra.TensorProduct.algebraMap_apply' (R := A) (A := B) (B := B) a)
    -- The maps `ψ₁` and `ψ₂` send `b` to the classes of `b ⊗ 1` and of `1 ⊗ b` modulo `K`.
    have := (hJ _ ψ₁).mp (hψ ▸ (hJ _ ψ₂).mpr fun b hb ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)) b hb
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp this)
  refine ⟨J.comap (algebraMap A B), fun C χ ↦ ?_⟩
  -- By definition `χ` is the algebra map of `C` over `A`.
  let : Algebra A C := χ.hom.toRingHom.toAlgebra
  have : IsScalarTower R A C := .of_algebraMap_eq fun r ↦ (χ.hom.commutes r).symm
  -- Test over the faithfully flat `C`-algebra `C ⊗[A] B`.
  let i : C ⟶ of R (C ⊗[A] B) := ofHom Algebra.TensorProduct.includeLeft
  let j : B ⟶ of R (C ⊗[A] B) := ofHom (Algebra.TensorProduct.includeRight.restrictScalars R)
  -- The two sides are the images of `a` in `C ⊗[A] B` through the two factors.
  have hij : χ ≫ i = φ ≫ j := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
    Algebra.TensorProduct.algebraMap_apply' (R := A) (A := C) (B := B) a
  -- The ring homomorphism underlying `i` is by definition the algebra map of `C ⊗[A] B` over `C`.
  have hi : i.hom.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr
      (inferInstance : Module.FaithfullyFlat C (C ⊗[A] B))
  have hmem : F.map χ.op.op x ∈ G.obj (op (op C)) ↔ ∀ b ∈ J, j.hom b = 0 := by
    rw [← hJ, ← hij, op_comp, op_comp, Functor.map_comp_apply]
    exact ⟨fun h ↦ G.map i.op.op h, fun h ↦ mem_obj_of_sieveOfSection_mem hF hG <|
      (fpqcTopology R).superset_covering ((Sieve.generate_le_iff _ _).2 (by rintro _ _ ⟨⟩; exact h))
        (generate_singleton_op_mem_fpqcTopology i hi)⟩
  have hcomm (a : A) : j.hom (algebraMap A B a) = i.hom (χ.hom a) := congr($(hij.symm).hom a)
  refine hmem.trans ⟨fun h a ha ↦ hi.injective ?_, fun h ↦ ?_⟩
  · simpa using (hcomm a).symm.trans (h _ ha)
  · rw [← mem_closedSubfunctor_iff, mem_closedSubfunctor_iff_le_ker, ← hdesc,
      Ideal.map_le_iff_le_comap]
    exact fun a ha ↦ by simpa [h a ha] using hcomm a

end TauCeti.FunctorOfPoints
