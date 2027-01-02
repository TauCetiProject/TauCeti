/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice
public import TauCeti.Geometry.Toric.Algebraic.Ray.Map
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive

/-!
# Face morphisms of cones with integral structure

A cell of a cone complex spans its own real space. Gluing it to a face of a larger cell
requires identifying the full lattice on that face. A map that doubles the generator of
a ray, for instance, identifies the real cones but misses half the lattice points.

We use the existing lattice and cone of each cell, so no choice of coordinates is needed.
The ordinary cone morphism condition is inclusion of the image cone in the target.
For a face morphism, use `h.faceOrderIso hj` to transport faces and `h.rayEmbedding hj`
to transport rays, where `hj` witnesses injectivity after scalar extension. For a full lattice
`hL`, take `hj := hL.isBaseChange.liftBaseChange_injective`. The lattice equality on the whole
image descends to every cone in the source space, which makes the face morphism condition
stable under composition.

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

/-- An injective additive map whose real image cone is a face and whose range is the full
sublattice of that face. When `IsIntegralLattice j` holds, the real extension is injective
and identifies the source cone with this face. -/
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

/-- Every cone in the source space inherits the full lattice on its image. -/
theorem map_coneSublattice (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (C : PointedCone ℝ V) :
    (coneSublattice i C).map f = coneSublattice j (C.map (hi.extend j f)) := by
  have hspan : LinearMap.range (hi.extend j f) ≤
      Submodule.span ℝ (σ.map (hi.extend j f) : Set V') := by
    rw [← Submodule.map_top, ← hi.span_range_eq_top, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [hi.extend_apply]
    apply mem_coneSublattice.mp
    rw [← h.range_eq]
    exact ⟨m, rfl⟩
  have hr : coneSublattice j (C.map (hi.extend j f)) ≤ f.range := by
    intro n hn
    rw [h.range_eq, mem_coneSublattice]
    rw [mem_coneSublattice, PointedCone.coe_map, ← Submodule.map_span] at hn
    exact hspan (LinearMap.map_le_range hn)
  refine Eq.trans ?_ (AddSubgroup.map_comap_eq_self hr)
  congr 1
  ext n
  rw [AddSubgroup.mem_comap, mem_coneSublattice, mem_coneSublattice,
    PointedCone.coe_map, ← Submodule.map_span, ← hi.extend_apply j f]
  exact (hi.extend_injective_of_liftBaseChange_injective hj h.injective).mem_set_image.symm

/-- Composing identifications with faces identifies the source with a face of the last cone. -/
theorem comp (hg : IsFaceMorphism hj k τ υ g) (hf : IsFaceMorphism hi j σ τ f)
    (hk : Function.Injective (k.toIntLinearMap.liftBaseChange ℝ)) :
    IsFaceMorphism hi k σ υ (g.comp f) where
  injective := hg.injective.comp hf.injective
  isFaceOf := by
    rw [← hi.extend_comp hj]
    exact hg.isFaceOf.map_comp hf.isFaceOf
      (hj.extend_injective_of_liftBaseChange_injective hk hg.injective)
  range_eq := by
    rw [AddMonoidHom.range_comp, hf.range_eq, hg.map_coneSublattice hk _,
      PointedCone.map_map, hi.extend_comp]

/-- Face morphisms cancel on the left: a map `f` from `σ` into `τ` is a face morphism as soon as its
composite with `g` is one, for any `g` which carries `τ` into `υ` and has injective real extension.
The map `g` itself need not be a face morphism. -/
theorem of_comp (h : IsFaceMorphism hi k σ υ (g.comp f))
    (hg : Function.Injective (hj.extend k g)) (hgle : τ.map (hj.extend k g) ≤ υ)
    (hle : σ.map (hi.extend j f) ≤ τ) : IsFaceMorphism hi j σ τ f := by
  have hmap : (σ.map (hi.extend j f)).map (hj.extend k g) = σ.map (hi.extend k (g.comp f)) := by
    rw [PointedCone.map_map, hi.extend_comp]
  have hg' : Function.Injective g := fun m n hmn ↦ hj.injective <| hg <| by
    rw [hj.extend_apply, hj.extend_apply, hmn]
  refine ⟨.of_comp (f := g) h.injective, .of_map_injective hg ?_, ?_⟩
  · rw [hmap]
    exact ⟨hmap ▸ Submodule.map_mono hle, fun hx hy ↦
      h.isFaceOf.mem_of_smul_add_mem (hgle hx) (hgle hy)⟩
  · -- Both subgroups are preimages under `g` of the lattice of the image of `σ` in the last space.
    rw [← AddSubgroup.comap_map_eq_self_of_injective hg' f.range, ← AddMonoidHom.range_comp,
      h.range_eq, ← hmap]
    ext n
    rw [AddSubgroup.mem_comap, mem_coneSublattice, mem_coneSublattice, PointedCone.coe_map,
      ← Submodule.map_span, ← hj.extend_apply k g]
    exact hg.mem_set_image

/-- Two parametrizations of the same face differ by a unique lattice isomorphism carrying
one source cone onto the other. In particular it is an automorphism for equal sources. -/
theorem existsUnique_addEquiv_of_map_eq {f' : N →+ N''}
    (hf : IsFaceMorphism hi k σ υ f')
    (hg : IsFaceMorphism hj k τ υ g)
    (hk : Function.Injective (k.toIntLinearMap.liftBaseChange ℝ))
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
  · have hinj := hj.extend_injective_of_liftBaseChange_injective hk hg.injective
    apply SetLike.coe_injective
    apply Set.image_injective.mpr hinj
    rw [← PointedCone.coe_map, ← PointedCone.coe_map, PointedCone.map_map, hi.extend_comp, hc, he]
  · intro e' he'
    ext x
    exact hg.injective (DFunLike.congr_fun (he'.2.trans hc.symm) x)

/-- A face morphism preserves primitive lattice vectors because its range is saturated. -/
theorem isPrimitive (h : IsFaceMorphism hi j σ τ f) [Module.Free ℤ N']
    {v : N} (hv : IsPrimitive v) : IsPrimitive (f v) := by
  apply hv.map_of_saturated h.injective
  rw [h.range_eq]
  exact AddSubgroup.saturated_iff_zsmul.2 fun _ _ hw ↦
    or_iff_not_imp_left.2 fun hk ↦ mem_coneSublattice_of_zsmul_mem hk hw

/-- The source faces correspond to the target faces below the image face. -/
noncomputable def faceOrderIso (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ)) :
    σ.Face ≃o Set.Iic (⟨_, h.isFaceOf⟩ : τ.Face) :=
  h.isFaceOf.faceOrderIso (hi.extend_injective_of_liftBaseChange_injective hj h.injective)

@[simp]
theorem toPointedCone_faceOrderIso (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (F : σ.Face) :
    (h.faceOrderIso hj F).val.toPointedCone = F.toPointedCone.map (hi.extend j f) :=
  h.isFaceOf.toPointedCone_faceOrderIso
    (hi.extend_injective_of_liftBaseChange_injective hj h.injective) F

@[simp]
theorem toPointedCone_faceOrderIso_symm (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (G : Set.Iic (⟨_, h.isFaceOf⟩ : τ.Face)) :
    ((h.faceOrderIso hj).symm G).toPointedCone = G.val.toPointedCone.comap (hi.extend j f) :=
  h.isFaceOf.toPointedCone_faceOrderIso_symm
    (hi.extend_injective_of_liftBaseChange_injective hj h.injective) G

@[simp]
theorem mem_faceOrderIso (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (F : σ.Face) {y : V'} :
    y ∈ (h.faceOrderIso hj F).val ↔ ∃ x ∈ F, hi.extend j f x = y :=
  h.isFaceOf.mem_faceOrderIso (hi.extend_injective_of_liftBaseChange_injective hj h.injective) F

@[simp]
theorem mem_faceOrderIso_symm (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (G : Set.Iic (⟨_, h.isFaceOf⟩ : τ.Face)) {x : V} :
    x ∈ (h.faceOrderIso hj).symm G ↔ hi.extend j f x ∈ G.val :=
  h.isFaceOf.mem_faceOrderIso_symm
    (hi.extend_injective_of_liftBaseChange_injective hj h.injective) G

/-- Transport by a face morphism preserves the dimension of each face. -/
@[simp]
theorem finrank_span_faceOrderIso (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (F : σ.Face) :
    Module.finrank ℝ (Submodule.span ℝ ((h.faceOrderIso hj F).val.toPointedCone : Set V')) =
      Module.finrank ℝ (Submodule.span ℝ (F.toPointedCone : Set V)) :=
  h.isFaceOf.finrank_span_faceOrderIso
    (hi.extend_injective_of_liftBaseChange_injective hj h.injective) F

/-- The ray embedding for the real extension of an integral face morphism. -/
noncomputable def rayEmbedding (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ)) :
    ToricRay σ ↪ ToricRay τ :=
  h.isFaceOf.rayEmbedding (hi.extend_injective_of_liftBaseChange_injective hj h.injective)

@[simp]
theorem toPointedCone_rayEmbedding (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ)) (ρ : ToricRay σ) :
    (h.rayEmbedding hj ρ).toPointedCone = ρ.toPointedCone.map (hi.extend j f) :=
  h.isFaceOf.toPointedCone_rayEmbedding
    (hi.extend_injective_of_liftBaseChange_injective hj h.injective) ρ

@[simp]
theorem mem_rayEmbedding (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    (ρ : ToricRay σ) {y : V'} :
    y ∈ h.rayEmbedding hj ρ ↔ ∃ x ∈ ρ, hi.extend j f x = y :=
  h.isFaceOf.mem_rayEmbedding (hi.extend_injective_of_liftBaseChange_injective hj h.injective) ρ

/-- The rays in the image are exactly those contained in the image face. -/
@[simp]
theorem range_rayEmbedding (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ)) :
    Set.range (h.rayEmbedding hj) =
      {ρ : ToricRay τ | ρ.toPointedCone ≤ σ.map (hi.extend j f)} :=
  h.isFaceOf.range_rayEmbedding (hi.extend_injective_of_liftBaseChange_injective hj h.injective)

/-- The identity face morphism fixes the rays of a spanning cone. -/
@[simp]
theorem rayEmbedding_id (h : IsFaceMorphism hi i σ σ (AddMonoidHom.id N)) :
    h.rayEmbedding hi.isBaseChange.liftBaseChange_injective =
      Function.Embedding.refl (ToricRay σ) := by
  have hface : (σ.map LinearMap.id).IsFaceOf σ := by rw [PointedCone.map_id]
  exact (PointedCone.IsFaceOf.rayEmbedding_congr hi.extend_id).trans hface.rayEmbedding_id

/-- Transport along a composite face morphism agrees with successive ray transport. -/
theorem rayEmbedding_comp (hg : IsFaceMorphism hj k τ υ g) (hf : IsFaceMorphism hi j σ τ f)
    (hk : Function.Injective (k.toIntLinearMap.liftBaseChange ℝ)) :
    (hg.comp hf hk).rayEmbedding hk =
      (hf.rayEmbedding hj.isBaseChange.liftBaseChange_injective).trans (hg.rayEmbedding hk) := by
  exact (PointedCone.IsFaceOf.rayEmbedding_congr (hi.extend_comp hj f g).symm).trans
    (hg.isFaceOf.rayEmbedding_comp hf.isFaceOf
      (hj.extend_injective_of_liftBaseChange_injective hk hg.injective)
      (hi.extend_injective hj hf.injective))

/-- A face morphism preserves and reflects primitive generators of rays. -/
@[simp]
theorem isPrimitiveGenerator_rayEmbedding (h : IsFaceMorphism hi j σ τ f)
    (hj : Function.Injective (j.toIntLinearMap.liftBaseChange ℝ))
    [Module.Free ℤ N'] {ρ : ToricRay σ} {v : N} :
    IsPrimitiveGenerator j (h.rayEmbedding hj ρ) (f v) ↔ IsPrimitiveGenerator i ρ v := by
  constructor
  · intro hv
    have hp : IsPrimitive (f.toIntLinearMap v) := by
      rw [AddMonoidHom.coe_toIntLinearMap]
      exact hv.isPrimitive
    refine isPrimitiveGenerator_iff.mpr ⟨?_, hp.of_map⟩
    obtain ⟨x, hx, he⟩ := (h.mem_rayEmbedding hj ρ).mp hv.mem
    have hinj := hi.extend_injective_of_liftBaseChange_injective hj h.injective
    exact hinj (he.trans (hi.extend_apply j f v).symm) ▸ hx
  · intro hv
    refine isPrimitiveGenerator_iff.mpr ⟨?_, h.isPrimitive hv.isPrimitive⟩
    exact (h.mem_rayEmbedding hj ρ).mpr ⟨i v, hv.mem, hi.extend_apply j f v⟩

/-- The primitive generator of a ray maps to the primitive generator of the image ray. -/
theorem map_primitiveGenerator (h : IsFaceMorphism hi j σ τ f) (hj : IsIntegralLattice j)
    (hσ : IsToricCone i σ) (hτ : IsToricCone j τ) (ρ : ToricRay σ) :
    f (primitiveGenerator hi hσ ρ) = primitiveGenerator hj hτ
      (h.rayEmbedding hj.isBaseChange.liftBaseChange_injective ρ) := by
  have := hj.free
  exact ((h.isPrimitiveGenerator_rayEmbedding hj.isBaseChange.liftBaseChange_injective).mpr
    (isPrimitiveGenerator_primitiveGenerator hi hσ ρ)).eq_primitiveGenerator hj hτ

end IsFaceMorphism

/-- A face with its own lattice and real span includes by a face morphism. -/
theorem isFaceMorphism_coneSublattice_subtype {C : PointedCone ℝ V}
    (h : IsIntegralLattice (coneSublatticeMap i C)) (hC : C.IsFaceOf σ) :
    IsFaceMorphism h i (C.comap (Submodule.span ℝ (C : Set V)).subtype) σ
      (coneSublattice i C).subtype := by
  constructor
  · exact Subtype.val_injective
  · simpa only [h.extend_coneSublattice_subtype, PointedCone.map_comap_span_subtype] using hC
  · rw [h.extend_coneSublattice_subtype, PointedCone.map_comap_span_subtype,
      AddSubgroup.range_subtype]

end TauCeti.Toric
