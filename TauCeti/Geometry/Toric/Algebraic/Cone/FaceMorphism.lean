/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Cone.Face.Map
public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive

/-!
# Face morphisms of cones with integral structure

A cell of a cone complex spans its own real space. Gluing it to a face of a larger cell
requires identifying the full lattice on that face. A map that doubles the generator of
a ray, for instance, identifies the real cones but misses half the lattice points.

We use the existing lattice and cone of each cell, so no choice of coordinates is needed.
The ordinary cone morphism condition is inclusion of the image cone in the target.
For a face morphism, use `h.isFaceOf.faceOrderIso (hi.extend_injective hj h.injective)`
to transport the face lattice. The lattice equality on the whole image descends to
every subcone, which makes the face morphism condition stable under composition.

## References

* R. Cavalieri, M. Chan, M. Ulirsch and J. Wise, *A moduli stack of tropical curves*, §2.1.
* D. Abramovich, L. Caporaso and S. Payne, *The tropicalization of the moduli space of curves*,
  §2.6.
-/

public section

namespace TauCeti.Toric

variable {N N' N'' V V' V'' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {j : N' →+ V'} {k : N'' →+ V''}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'} {υ : PointedCone ℝ V''}

/-- An integral cone morphism identifying its source with a face of the target,
including the entire sublattice in the span of that face. -/
structure IsFaceMorphism (hi : IsIntegralLattice i) (j : N' →+ V')
    (σ : PointedCone ℝ V) (τ : PointedCone ℝ V') (f : N →+ N') : Prop where
  /-- The lattice map is injective. -/
  injective : Function.Injective f
  /-- Its real image is a face. -/
  isFaceOf : (σ.map (hi.extend j f)).IsFaceOf τ
  /-- Its integral image is the lattice of the image face. -/
  range_eq : f.range = coneSublattice j (σ.map (hi.extend j f))

namespace IsFaceMorphism

variable {hi : IsIntegralLattice i} {hj : IsIntegralLattice j} {f : N →+ N'} {g : N' →+ N''}

/-- The identity on a spanning cone is a face morphism. -/
theorem id (hi : IsIntegralLattice i) (hσ : Submodule.span ℝ (σ : Set V) = ⊤) :
    IsFaceMorphism hi i σ σ (AddMonoidHom.id N) where
  injective := Function.injective_id
  isFaceOf := by rw [hi.extend_id, PointedCone.map_id]
  range_eq := by
    rw [hi.extend_id, PointedCone.map_id]
    ext n
    simp [hσ]

/-- Every subcone inherits the full lattice on its image, even if it is not a face. -/
theorem map_coneSublattice (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j)
    {C : PointedCone ℝ V} (hC : C ≤ σ) :
    (coneSublattice i C).map f = coneSublattice j (C.map (hi.extend j f)) := by
  have hr : coneSublattice j (C.map (hi.extend j f)) ≤ f.range := by
    rw [h.range_eq]
    exact coneSublattice_mono (Submodule.map_mono hC)
  refine Eq.trans ?_ (AddSubgroup.map_comap_eq_self hr)
  congr 1
  ext n
  rw [AddSubgroup.mem_comap, mem_coneSublattice, mem_coneSublattice,
    PointedCone.coe_map, ← Submodule.map_span, ← hi.extend_apply j f]
  exact (hi.extend_injective hj h.injective).mem_set_image.symm

/-- Composing identifications with faces identifies the source with a face of the last cone. -/
theorem comp (hg : IsFaceMorphism hj k τ υ g) (hf : IsFaceMorphism hi j σ τ f)
    (hk : IsIntegralLattice k) : IsFaceMorphism hi k σ υ (g.comp f) where
  injective := hg.injective.comp hf.injective
  isFaceOf := by
    rw [← hi.extend_comp hj, ← PointedCone.map_map]
    exact (hf.isFaceOf.map _ (hj.extend_injective hk hg.injective)).trans hg.isFaceOf
  range_eq := by
    rw [AddMonoidHom.range_comp, hf.range_eq, hg.map_coneSublattice hk hf.isFaceOf.le,
      PointedCone.map_map, hi.extend_comp]

/-- Two parametrizations of the same face differ by a unique lattice isomorphism carrying
one source cone onto the other. In particular it is an automorphism for equal sources. -/
theorem existsUnique_addEquiv_of_map_eq {f' : N →+ N''}
    (hf : IsFaceMorphism hi k σ υ f')
    (hg : IsFaceMorphism hj k τ υ g) (hk : IsIntegralLattice k)
    (he : σ.map (hi.extend k f') = τ.map (hj.extend k g)) :
    ∃! e : N ≃+ N', σ.map (hi.extend j e.toAddMonoidHom) = τ ∧
      g.comp e.toAddMonoidHom = f' := by
  have hr : f'.range = g.range := by rw [hf.range_eq, hg.range_eq, he]
  let e := (AddMonoidHom.ofInjective hf.injective).trans
    ((AddEquiv.addSubgroupCongr hr).trans (AddMonoidHom.ofInjective hg.injective).symm)
  have hc : g.comp e.toAddMonoidHom = f' := by
    ext x
    simp [e, AddMonoidHom.apply_ofInjective_symm, AddMonoidHom.ofInjective_apply]
  refine ⟨e, ⟨?_, hc⟩, ?_⟩
  · have hinj := hj.extend_injective hk hg.injective
    apply SetLike.coe_injective
    apply Set.image_injective.mpr hinj
    rw [← PointedCone.coe_map, ← PointedCone.coe_map, PointedCone.map_map, hi.extend_comp, hc, he]
  · intro e' he'
    ext x
    exact hg.injective (DFunLike.congr_fun (he'.2.trans hc.symm) x)

/-- A face morphism preserves primitive lattice vectors because its range is saturated. -/
theorem isPrimitive (h : IsFaceMorphism hi j σ τ f) [Module.Free ℤ N']
    {v : N} (hv : IsPrimitive v) : IsPrimitive (f v) := by
  obtain ⟨d, w, hd, hw, he⟩ := exists_eq_nsmul_isPrimitive
    ((h.injective.ne hv.ne_zero).trans_eq (map_zero f))
  have hw' : w ∈ f.range := by
    rw [h.range_eq]
    apply mem_coneSublattice_of_zsmul_mem (k := (d : ℤ)) (by positivity)
    rw [natCast_zsmul, ← he, ← h.range_eq]
    exact ⟨v, rfl⟩
  obtain ⟨u, rfl⟩ := hw'
  rw [← map_nsmul] at he
  have hd' := hv.eq_one_of_eq_nsmul (h.injective he)
  rw [he, hd', one_smul]
  exact hw

/-- The embedding of rays induced by a face morphism. -/
noncomputable def rayEmbedding (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j) :
    ToricRay σ ↪ ToricRay τ where
  toFun ρ := by
    have hf := hi.extend_injective hj h.injective
    refine ⟨(h.isFaceOf.faceOrderIso hf ρ.val).val, ?_⟩
    rw [PointedCone.IsFaceOf.faceOrderIso_finrank_span]
    exact ρ.property
  inj' := fun _ _ he ↦ Subtype.ext <|
    (h.isFaceOf.faceOrderIso (hi.extend_injective hj h.injective)).injective
      (Subtype.ext (congrArg (fun r : ToricRay τ ↦ r.val) he))

@[simp]
theorem rayEmbedding_apply_toPointedCone (h : IsFaceMorphism hi j σ τ f)
    (hj : IsIntegralLattice j) (ρ : ToricRay σ) :
    (h.rayEmbedding hj ρ).toPointedCone = ρ.toPointedCone.map (hi.extend j f) :=
  h.isFaceOf.faceOrderIso_apply _ _

@[simp]
theorem mem_rayEmbedding (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j)
    (ρ : ToricRay σ) {y : V'} :
    y ∈ h.rayEmbedding hj ρ ↔ ∃ x ∈ ρ, hi.extend j f x = y := by
  -- Ray membership is membership in the underlying pointed cone.
  change y ∈ (h.rayEmbedding hj ρ).toPointedCone ↔ _
  rw [rayEmbedding_apply_toPointedCone]
  exact PointedCone.mem_map

/-- The image rays are precisely the rays lying in the image face. -/
@[simp]
theorem range_rayEmbedding (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j) :
    Set.range (h.rayEmbedding hj) =
      {ρ : ToricRay τ | ρ.toPointedCone ≤ σ.map (hi.extend j f)} := by
  have hf := hi.extend_injective hj h.injective
  let e := h.isFaceOf.faceOrderIso hf
  ext ρ
  constructor
  · rintro ⟨ν, rfl⟩
    simp only [Set.mem_ofPred_eq, rayEmbedding_apply_toPointedCone]
    exact Submodule.map_mono ν.val.isFaceOf.le
  · intro hρ
    obtain ⟨F, hF⟩ := e.surjective ⟨ρ.val, hρ⟩
    have hdim := h.isFaceOf.faceOrderIso_finrank_span hf F
    rw [hF] at hdim
    exact ⟨⟨F, hdim.symm.trans ρ.property⟩, Subtype.ext (congrArg (fun G ↦ G.val) hF)⟩

/-- The identity on a spanning cone fixes its rays. -/
@[simp]
theorem rayEmbedding_id (hi : IsIntegralLattice i) (hσ : Submodule.span ℝ (σ : Set V) = ⊤) :
    (id hi hσ).rayEmbedding hi = Function.Embedding.refl (ToricRay σ) := by
  apply Function.Embedding.ext
  intro ρ
  apply SetLike.ext
  intro y
  simp

/-- Ray transport respects composition. The intermediate cone is supplied by the two
face morphisms and cannot be inferred from the composite alone. -/
theorem rayEmbedding_comp (hg : IsFaceMorphism hj k τ υ g) (hf : IsFaceMorphism hi j σ τ f)
    (hk : IsIntegralLattice k) :
    (hg.comp hf hk).rayEmbedding hk = (hf.rayEmbedding hj).trans (hg.rayEmbedding hk) := by
  apply Function.Embedding.ext
  intro ρ
  apply SetLike.ext'
  -- Compare the carriers via the underlying pointed cones.
  apply congrArg (fun C : PointedCone ℝ V'' ↦ (C : Set V''))
  simp [rayEmbedding_apply_toPointedCone, PointedCone.map_map]

/-- The primitive generator of a ray maps to the primitive generator of the image ray. -/
theorem map_primitiveGenerator (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j)
    (hσ : IsToricCone i σ) (hτ : IsToricCone j τ) (ρ : ToricRay σ) :
    f (primitiveGenerator hi hσ ρ) = primitiveGenerator hj hτ (h.rayEmbedding hj ρ) := by
  have := hj.free
  apply IsPrimitiveGenerator.eq_primitiveGenerator
  refine isPrimitiveGenerator_iff.mpr ⟨?_, h.isPrimitive (primitiveGenerator_isPrimitive hi hσ ρ)⟩
  exact (h.mem_rayEmbedding hj ρ).mpr
    ⟨_, primitiveGenerator_mem hi hσ ρ, hi.extend_apply j f _⟩

end IsFaceMorphism

/-- A face with its own lattice and real span includes by a face morphism. -/
theorem isFaceMorphism_coneSublattice_subtype {C : PointedCone ℝ V}
    (h : IsIntegralLattice (coneSublatticeMap i C)) (hC : C.IsFaceOf σ) :
    IsFaceMorphism h i (C.comap (Submodule.span ℝ (C : Set V)).subtype) σ
      (coneSublattice i C).subtype := by
  let L := Submodule.span ℝ (C : Set V)
  have he : (C.comap L.subtype).map (h.extend i (coneSublattice i C).subtype) = C := by
    rw [h.extend_coneSublattice_subtype]
    exact Submodule.map_comap_eq_of_le (f := (L.subtype : L →ₗ[Nonneg ℝ] V))
      fun x hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  exact ⟨Subtype.val_injective, he.symm ▸ hC, by rw [he, AddSubgroup.range_subtype]⟩

end TauCeti.Toric
