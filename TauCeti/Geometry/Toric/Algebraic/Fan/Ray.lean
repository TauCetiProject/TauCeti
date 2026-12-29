/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Ray.Face
public import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
import TauCeti.Geometry.Toric.Algebraic.Cone.Finiteness

/-!
# Rays of a finite toric fan

A ray of a fan is a one-dimensional cone belonging to the fan. This intrinsic indexing type is
finite and agrees, below any cone of the fan, with the rays of that cone. Every nonzero cone of a
fan contains a ray; this follows from the generation of a toric cone by its rays.

The global ray type is the natural index for invariant boundary components of a toric variety.
Containment of cones is detected by their rays, and any set of rays lying in a simplicial cone
is the ray set of one of its faces. These facts determine which boundary components intersect.
Fan equivalences transport rays functorially, and the rays of an open subfan embed as exactly
the ambient rays whose cones belong to the subfan. These comparisons identify the indices of
boundary components under toric isomorphisms and restriction to invariant open subspaces.

## Main declarations

* `TauCeti.Toric.Fan.Ray`: the one-dimensional cones of a fan.
* `TauCeti.Toric.Fan.Ray.ofToricRay`: a ray of a cone of the fan, viewed as a fan ray.
* `TauCeti.Toric.Fan.Ray.toToricRay`: a fan ray contained in a cone, viewed as a ray of that cone.
* `TauCeti.Toric.Fan.rayEquiv`: the equivalence between rays below a cone and its toric rays.
* `TauCeti.Toric.Fan.rayCardEquiv`: an enumeration of the fan rays.
* `TauCeti.Toric.Fan.raySlice`: the rays of a cone corresponding to a finite set of fan rays.
* `TauCeti.Toric.Fan.Ray.primitiveGenerator`: the primitive lattice generator of a fan ray, which
  is its canonical primitive generator as a ray of every cone of the fan containing it.
* `TauCeti.Toric.IsExtendingBasis.primitiveGenerator_ofToricRay`: an integral basis extending the
  primitive ray generators of a cone of the fan sends the index of a ray to its primitive generator.
* `TauCeti.Toric.Fan.mem_dualSemigroup_iff_forall_ray_le`: dual-semigroup membership is
  nonnegativity on the primitive generators of the fan rays in the cone.
* `TauCeti.Toric.Fan.IsComplete.eq_zero_of_forall_ray_nonneg`: on a complete fan, a character
  with values in a linearly ordered monoid which is nonnegative on every primitive ray generator
  vanishes.
* `TauCeti.Toric.Fan.isEmpty_ray_ofCone_bot`: the fan of the zero cone has no rays.
* `TauCeti.Toric.Fan.Ray.toCone_eq_hull_primitiveGenerator`: the cone of a fan ray is spanned by
  its primitive generator.
* `TauCeti.Toric.Fan.Ray.primitiveGenerator_mem_iff`: a cone of the fan contains the primitive
  generator of a ray exactly when it contains the ray.
* `TauCeti.Toric.Fan.exists_ray_le_of_ne_bot`: every nonzero cone of a fan contains a ray.
* `TauCeti.Toric.Fan.le_iff_forall_ray_le`: containment of cones is detected by their rays.
* `TauCeti.Toric.Fan.exists_cone_rays_eq`: a collection of rays in a simplicial cone is exactly
  the ray set of a face.
* `TauCeti.Toric.Fan.subfanRayEmbedding`: the ambient inclusion of the rays of an open subfan.
* `TauCeti.Toric.FanEquiv.rayEquiv`: the ray equivalence induced by a fan equivalence.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.2 and 3.1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§1.2 and 3.2.
-/

public section

namespace TauCeti.Toric.Fan

universe u

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Phi : Fan i)

/-- A ray of a fan is a one-dimensional cone belonging to the fan. -/
abbrev Ray : Type _ :=
  {rho : Phi.cones //
    Module.finrank ℝ (Submodule.span ℝ (rho.val : Set V)) = 1}

namespace Ray

/-- The cone of the fan underlying a fan ray. -/
abbrev toCone (rho : Phi.Ray) : Phi.cones := rho.val

/-- The cone underlying a fan ray has one-dimensional linear span. -/
@[simp]
theorem finrank_span (rho : Phi.Ray) :
    Module.finrank ℝ (Submodule.span ℝ (rho.toCone.val : Set V)) = 1 :=
  rho.property

/-- A ray of a cone belonging to a fan is a ray of the fan. -/
def ofToricRay (sigma : Phi.cones) (rho : ToricRay sigma.val) : Phi.Ray :=
  ⟨⟨rho.toPointedCone, Phi.mem_of_isFaceOf sigma.property rho.val.isFaceOf⟩, rho.property⟩

@[simp]
theorem toCone_ofToricRay (sigma : Phi.cones) (rho : ToricRay sigma.val) :
    (ofToricRay Phi sigma rho).toCone.val = rho.toPointedCone :=
  (rfl)

/-- A toric ray, viewed as a fan ray, is contained in its original cone. -/
theorem toCone_ofToricRay_le (sigma : Phi.cones) (rho : ToricRay sigma.val) :
    (ofToricRay Phi sigma rho).toCone ≤ sigma := by
  exact Subtype.coe_le_coe.1 (toCone_ofToricRay Phi sigma rho ▸ rho.val.isFaceOf.le)

/-- A fan ray contained in a cone is a ray of that cone. -/
def toToricRay (rho : Phi.Ray) (sigma : Phi.cones) (h : rho.toCone ≤ sigma) :
    ToricRay sigma.val :=
  ⟨⟨rho.toCone.val, Phi.isFaceOf_of_le sigma.property rho.toCone.property h⟩, rho.property⟩

@[simp]
theorem toPointedCone_toToricRay (rho : Phi.Ray) (sigma : Phi.cones)
    (h : rho.toCone ≤ sigma) :
    (rho.toToricRay Phi sigma h).toPointedCone = rho.toCone.val :=
  (rfl)

/-- A fan ray is not the zero cone. -/
theorem toCone_ne_bot (rho : Phi.Ray) : rho.toCone.val ≠ ⊥ := by
  exact (rho.toToricRay Phi rho.toCone le_rfl).toPointedCone_ne_bot

/-- Viewing a fan ray as a ray of a cone containing it, and then again as a fan ray, recovers the
original fan ray. -/
@[simp]
theorem ofToricRay_toToricRay (rho : Phi.Ray) (sigma : Phi.cones) (h : rho.toCone ≤ sigma) :
    ofToricRay Phi sigma (rho.toToricRay Phi sigma h) = rho :=
  (rfl)

/-- Viewing a ray of a cone as a fan ray, and then again as a ray of that cone, recovers the
original ray. -/
@[simp]
theorem toToricRay_ofToricRay (sigma : Phi.cones) (rho : ToricRay sigma.val)
    (h : (ofToricRay Phi sigma rho).toCone ≤ sigma) :
    (ofToricRay Phi sigma rho).toToricRay Phi sigma h = rho :=
  ToricRay.toPointedCone_injective rfl

variable {Phi}

/-- The primitive lattice generator of a fan ray: the primitive lattice vector pointing along the
ray, which is the canonical primitive generator of the ray viewed as a ray of any cone of the fan
containing it (`TauCeti.Toric.Fan.Ray.primitiveGenerator_toToricRay`). -/
noncomputable def primitiveGenerator (rho : Phi.Ray) : N :=
  Toric.primitiveGenerator Phi.lattice (Phi.isToricCone rho.toCone.property)
    (rho.toToricRay Phi rho.toCone le_rfl)

/-- The primitive generator of a fan ray is a primitive generator of that ray viewed as a ray of
any cone of the fan containing it. -/
theorem isPrimitiveGenerator_primitiveGenerator (rho : Phi.Ray) (sigma : Phi.cones)
    (h : rho.toCone ≤ sigma) :
    IsPrimitiveGenerator i (rho.toToricRay Phi sigma h) rho.primitiveGenerator := by
  -- Both toric rays have the fan ray's cone as underlying cone, so membership transfers.
  have h' := Toric.isPrimitiveGenerator_primitiveGenerator Phi.lattice
    (Phi.isToricCone rho.toCone.property) (rho.toToricRay Phi rho.toCone le_rfl)
  exact isPrimitiveGenerator_iff.2 ⟨h'.mem, h'.isPrimitive⟩

/-- The canonical primitive generator of a fan ray, viewed as a ray of a cone of the fan containing
it, is the primitive generator of the fan ray. -/
@[simp]
theorem primitiveGenerator_toToricRay (rho : Phi.Ray) (sigma : Phi.cones)
    (h : rho.toCone ≤ sigma) :
    Toric.primitiveGenerator Phi.lattice (Phi.isToricCone sigma.property)
      (rho.toToricRay Phi sigma h) = rho.primitiveGenerator :=
  ((rho.isPrimitiveGenerator_primitiveGenerator sigma h).eq_primitiveGenerator Phi.lattice
    (Phi.isToricCone sigma.property)).symm

/-- The primitive generator of a ray of a cone of the fan, viewed as a fan ray, is its canonical
primitive generator as a ray of that cone. -/
@[simp]
theorem primitiveGenerator_ofToricRay (sigma : Phi.cones) (rho : ToricRay sigma.val) :
    (ofToricRay Phi sigma rho).primitiveGenerator =
      Toric.primitiveGenerator Phi.lattice (Phi.isToricCone sigma.property) rho :=
  ((ofToricRay Phi sigma rho).primitiveGenerator_toToricRay sigma
    (toCone_ofToricRay_le Phi sigma rho)).symm

/-- If an integral basis `b` extends the primitive ray generators of a cone of the fan along `r`,
then the primitive generator of a ray of that cone, viewed as a fan ray, is the basis vector at
the index of the ray. -/
theorem _root_.TauCeti.Toric.IsExtendingBasis.primitiveGenerator_ofToricRay
    {sigma : Phi.cones} {n : ℕ} {b : Module.Basis (Fin n) ℤ N} {r : ToricRay sigma.val ↪ Fin n}
    (hb : IsExtendingBasis i b r) (rho : ToricRay sigma.val) :
    (ofToricRay Phi sigma rho).primitiveGenerator = b (r rho) := by
  rw [Fan.Ray.primitiveGenerator_ofToricRay]
  exact ((hb.isPrimitiveGenerator_apply rho).eq_primitiveGenerator Phi.lattice _).symm

/-- A lattice vector is the primitive generator of a fan ray exactly when it is a primitive vector
lying on the ray. -/
theorem primitiveGenerator_eq_iff (rho : Phi.Ray) {v : N} :
    rho.primitiveGenerator = v ↔ i v ∈ rho.toCone.val ∧ IsPrimitive v := by
  refine ⟨fun h ↦ h ▸ ⟨(rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl).mem,
    (rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl).isPrimitive⟩, fun h ↦ ?_⟩
  have hv : IsPrimitiveGenerator i (rho.toToricRay Phi rho.toCone le_rfl) v :=
    isPrimitiveGenerator_iff.2 h
  exact (hv.eq_primitiveGenerator Phi.lattice (Phi.isToricCone rho.toCone.property)).symm

/-- The image of the primitive generator of a fan ray lies on the ray. -/
@[simp]
theorem primitiveGenerator_mem (rho : Phi.Ray) : i rho.primitiveGenerator ∈ rho.toCone.val :=
  (rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl).mem

/-- The primitive generator of a fan ray is primitive. -/
@[simp]
theorem primitiveGenerator_isPrimitive (rho : Phi.Ray) : IsPrimitive rho.primitiveGenerator :=
  (rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl).isPrimitive

/-- The cone of a fan ray is spanned by its primitive generator. -/
theorem toCone_eq_hull_primitiveGenerator (rho : Phi.Ray) :
    rho.toCone.val = PointedCone.hull ℝ {i rho.primitiveGenerator} := by
  have h := rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl
  have hne : i rho.primitiveGenerator ≠ 0 := fun h0 ↦
    rho.primitiveGenerator_isPrimitive.ne_zero (Phi.lattice.injective (h0.trans i.map_zero.symm))
  exact (rho.toToricRay Phi rho.toCone le_rfl).eq_hull_singleton
    ((Phi.isToricCone rho.toCone.property).salient.anti le_rfl) h.mem hne

/-- A cone of a fan contains the primitive generator of a ray if and only if it contains the
ray. -/
theorem primitiveGenerator_mem_iff (rho : Phi.Ray) (sigma : Phi.cones) :
    i rho.primitiveGenerator ∈ sigma.val ↔ rho.toCone ≤ sigma := by
  rw [← Subtype.coe_le_coe, rho.toCone_eq_hull_primitiveGenerator,
    Submodule.span_singleton_le_iff_mem]

/-- A cone generated by one nonzero vector defines a ray of the fan. -/
def ofHullSingleton {Φ : Fan i} {σ : PointedCone ℝ V} {v : V}
    (hσ : σ ∈ Φ.cones) (hv : v ≠ 0) (h : σ = PointedCone.hull ℝ {v}) : Φ.Ray :=
  ⟨⟨σ, hσ⟩, (congrArg (fun C : PointedCone ℝ V ↦ Module.finrank ℝ (Submodule.span ℝ (C : Set V)))
    h).trans (PointedCone.finrank_span_coe_hull_singleton hv)⟩

@[simp] theorem toCone_ofHullSingleton {Φ : Fan i} {σ : PointedCone ℝ V} {v : V}
    (hσ : σ ∈ Φ.cones) (hv : v ≠ 0) (h : σ = PointedCone.hull ℝ {v}) :
    (ofHullSingleton hσ hv h).toCone.val = σ := by rfl

end Ray

/-- An integral character lies in the dual semigroup of a cone of a fan exactly when it is
nonnegative on the primitive generator of every fan ray contained in the cone. -/
theorem mem_dualSemigroup_iff_forall_ray_le (sigma : Phi.cones) (u : N →+ ℤ) :
    u ∈ dualSemigroup Phi.lattice sigma.val ↔
      ∀ rho : Phi.Ray, rho.toCone ≤ sigma → 0 ≤ u rho.primitiveGenerator := by
  rw [mem_dualSemigroup_iff_primitiveGenerator Phi.lattice (Phi.isToricCone sigma.property)]
  refine ⟨fun h rho hrho ↦ ?_, fun h rho ↦ ?_⟩
  · simpa using h (rho.toToricRay Phi sigma hrho)
  · simpa using h (Ray.ofToricRay Phi sigma rho) (Ray.toCone_ofToricRay_le Phi sigma rho)

variable {Phi} in
/-- On a complete fan, an additive map from the lattice into a linearly ordered monoid which is
nonnegative on the primitive generator of every ray vanishes. -/
theorem IsComplete.eq_zero_of_forall_ray_nonneg (hPhi : Phi.IsComplete) {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] {u : N →+ R}
    (hu : ∀ rho : Phi.Ray, 0 ≤ u rho.primitiveGenerator) : u = 0 := by
  have hnonneg (n : N) : 0 ≤ u n := by
    obtain ⟨sigma, hsigma, hn⟩ := Phi.isComplete_iff.1 hPhi (i n)
    rw [← (Phi.isToricCone hsigma).hull_primitiveGenerator Phi.lattice] at hn
    refine Phi.lattice.apply_nonneg_of_mem_hull_image ?_ hn
    rintro _ ⟨rho, rfl⟩
    simpa using hu (Ray.ofToricRay Phi ⟨sigma, hsigma⟩ rho)
  ext n
  refine le_antisymm ?_ (hnonneg n)
  calc u n ≤ u n + u (-n) := le_add_of_nonneg_right (hnonneg (-n))
    _ = 0 := by rw [← map_add, add_neg_cancel, map_zero]

/-- A character exposing a face is strictly positive on the primitive generator of every ray
of the larger cone outside the face. -/
theorem apply_primitiveGenerator_pos_of_inf_ker_eq_face {sigma tau : Phi.cones} {m : N →+ ℤ}
    (hm : m ∈ dualSemigroup Phi.lattice sigma.val)
    (htau : sigma.val ⊓
      PointedCone.ofSubmodule (LinearMap.ker (Phi.lattice.realCharacter m)) = tau.val)
    {rho : Phi.Ray} (hσ : rho.toCone ≤ sigma) (hτ : ¬rho.toCone ≤ tau) :
    0 < m rho.primitiveGenerator := by
  have hnonneg := (Phi.mem_dualSemigroup_iff_forall_ray_le sigma m).1 hm rho hσ
  refine lt_of_le_of_ne hnonneg fun hz ↦ hτ ?_
  have hgen : i rho.primitiveGenerator ∈ tau.val := by
    rw [← htau]
    exact ⟨hσ rho.primitiveGenerator_mem, by simp [Phi.lattice.realCharacter_apply, ← hz]⟩
  let r := rho.toToricRay Phi rho.toCone le_rfl
  exact r.toPointedCone_le_of_mem
    ((Phi.isToricCone rho.toCone.property).salient.anti r.val.isFaceOf.le)
    (rho.isPrimitiveGenerator_primitiveGenerator rho.toCone le_rfl).mem
    (by simpa only [map_zero] using
      Phi.lattice.injective.ne rho.primitiveGenerator_isPrimitive.ne_zero) hgen

/-- The fan rays contained in a cone are exactly the toric rays of that cone. -/
def rayEquiv (sigma : Phi.cones) :
    {rho : Phi.Ray // rho.toCone ≤ sigma} ≃ ToricRay sigma.val where
  toFun rho := rho.val.toToricRay Phi sigma rho.property
  invFun rho := ⟨Ray.ofToricRay Phi sigma rho, rho.val.isFaceOf.le⟩
  left_inv rho := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv rho := by
    apply Subtype.ext
    apply PointedCone.Face.ext
    exact fun _ ↦ Iff.rfl

/-- The equivalence from fan rays below a cone to its toric rays uses the same underlying cone. -/
@[simp]
theorem rayEquiv_apply (sigma : Phi.cones)
    (rho : {rho : Phi.Ray // rho.toCone ≤ sigma}) :
    Phi.rayEquiv sigma rho = rho.val.toToricRay Phi sigma rho.property :=
  (rfl)

/-- The inverse equivalence views a toric ray as a cone belonging to the fan. -/
@[simp]
theorem rayEquiv_symm_apply (sigma : Phi.cones) (rho : ToricRay sigma.val) :
    (Phi.rayEquiv sigma).symm rho =
      ⟨Ray.ofToricRay Phi sigma rho, Ray.toCone_ofToricRay_le Phi sigma rho⟩ :=
  (rfl)

/-- An enumeration of `Phi.Ray` lifted to universe `u`. -/
noncomputable def rayCardEquiv : ULift.{u} (Fin (Nat.card Phi.Ray)) ≃ Phi.Ray :=
  Equiv.ulift.trans (Finite.equivFin Phi.Ray).symm

/-- The rays of a cone `σ` belonging to a subset `J : Finset Phi.Ray`. -/
noncomputable def raySlice (J : Finset Phi.Ray) (σ : Phi.cones) : Finset (ToricRay σ.val) :=
  J.preimage (Ray.ofToricRay Phi σ) (Function.Injective.injOn (f := Ray.ofToricRay Phi σ)
    (Subtype.val_injective.comp (Phi.rayEquiv σ).symm.injective))

/-- A ray of `σ` belongs to `raySlice J σ` iff the corresponding fan ray belongs to `J`. -/
@[simp]
theorem mem_raySlice {J : Finset Phi.Ray} {σ : Phi.cones} {τ : ToricRay σ.val} :
    τ ∈ Phi.raySlice J σ ↔ Ray.ofToricRay Phi σ τ ∈ J :=
  Finset.mem_preimage

/-- When every ray in `J` lies in `σ`, `raySlice J σ` has the same cardinality as `J`. -/
theorem card_raySlice {J : Finset Phi.Ray} {σ : Phi.cones}
    (h : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    (Phi.raySlice J σ).card = J.card := by
  classical
  refine (Finset.card_preimage J (Ray.ofToricRay Phi σ) _).trans ?_
  rw [Finset.filter_true_of_mem]
  intro ρ hρ
  refine ⟨Phi.rayEquiv σ ⟨ρ, h ρ hρ⟩, ?_⟩
  simpa only [rayEquiv_symm_apply] using
    congrArg Subtype.val ((Phi.rayEquiv σ).symm_apply_apply ⟨ρ, h ρ hρ⟩)

/-- Every nonzero cone of a fan contains a ray of the fan. -/
theorem exists_ray_le_of_ne_bot (sigma : Phi.cones) (hσ : sigma.val ≠ ⊥) :
    ∃ rho : Phi.Ray, rho.toCone ≤ sigma := by
  let rho := Classical.choice (ToricRay.nonempty_of_ne_bot
    (Phi.isToricCone sigma.property).fg (Phi.isToricCone sigma.property).salient hσ)
  exact ⟨Ray.ofToricRay Phi sigma rho, rho.val.isFaceOf.le⟩

/-- The fan of the zero cone, whose toric variety is the dense torus, has no rays. -/
instance isEmpty_ray_ofCone_bot (hi : IsIntegralLattice i) :
    IsEmpty (ofCone hi (isToricCone_bot i)).Ray :=
  ⟨fun rho ↦ rho.toCone_ne_bot _
    (le_antisymm ((mem_ofCone_cones hi _).1 rho.toCone.property).le bot_le)⟩

/-- Containment of fan cones is detected by their rays. No regularity is needed. -/
theorem le_iff_forall_ray_le {sigma tau : Phi.cones} :
    sigma ≤ tau ↔ ∀ rho : Phi.Ray, rho.toCone ≤ sigma → rho.toCone ≤ tau := by
  refine ⟨fun h _ hrho ↦ hrho.trans h, fun h ↦ ?_⟩
  apply Subtype.coe_le_coe.mp
  rw [← ToricRay.iSup_toPointedCone (Phi.isToricCone sigma.property).fg
    (Phi.isToricCone sigma.property).salient]
  exact iSup_le fun rho ↦ h (Ray.ofToricRay Phi sigma rho)
    (Ray.toCone_ofToricRay_le Phi sigma rho)

/-- Any collection of rays contained in a simplicial cone of a fan is exactly the collection of
rays of a face of that cone. This includes the empty collection, which gives the zero cone. -/
theorem exists_cone_rays_eq {S : Set Phi.Ray} {sigma : Phi.cones}
    (hSigma : sigma.val.IsSimplicial) (hS : ∀ rho ∈ S, rho.toCone ≤ sigma) :
    ∃ tau : Phi.cones, tau ≤ sigma ∧ ∀ rho : Phi.Ray, rho.toCone ≤ tau ↔ rho ∈ S := by
  let A : Set (ToricRay sigma.val) := {rho | Ray.ofToricRay Phi sigma rho ∈ S}
  obtain ⟨F, hF⟩ := exists_face_rays_eq_of_isSimplicial hSigma A
  let tau : Phi.cones := ⟨F.toPointedCone, Phi.mem_of_isFaceOf sigma.property F.isFaceOf⟩
  have hTau : tau ≤ sigma := F.isFaceOf.le
  have hRay (rho : Phi.Ray) (h : rho.toCone ≤ sigma) : rho.toCone ≤ tau ↔ rho ∈ S := by
    let nu := rho.toToricRay Phi sigma h
    have hInverse := congrArg Subtype.val ((Phi.rayEquiv sigma).symm_apply_apply ⟨rho, h⟩)
    simp only [rayEquiv_apply, rayEquiv_symm_apply, Subtype.coe_mk] at hInverse
    rw [← Subtype.coe_le_coe]
    simpa only [nu, Ray.toPointedCone_toToricRay, A, Set.mem_ofPred_eq,
      hInverse, tau] using hF nu
  refine ⟨tau, hTau, fun rho ↦ ⟨fun h ↦ (hRay rho (h.trans hTau)).mp h,
    fun h ↦ (hRay rho (hS rho h)).mpr h⟩⟩

section Subfan

variable (S : Set (PointedCone ℝ V)) (hS : S ⊆ Phi.cones)
  (hface : ∀ ⦃sigma tau⦄, sigma ∈ S → tau.IsFaceOf sigma → tau ∈ S)

/-- The rays of an open subfan embed in the rays of the ambient fan without changing cones. -/
def subfanRayEmbedding : (Phi.subfan S hS hface).Ray ↪ Phi.Ray where
  toFun rho := ⟨⟨rho.toCone.val, hS (by simpa only [subfan_cones] using rho.toCone.property)⟩,
      rho.property⟩
  inj' := by
    intro rho tau h
    exact Subtype.ext (Subtype.ext (congrArg (fun r ↦ r.toCone.val) h))

/-- The ray embedding of a subfan leaves the underlying cone unchanged. -/
@[simp]
theorem toCone_subfanRayEmbedding (rho : (Phi.subfan S hS hface).Ray) :
    (Phi.subfanRayEmbedding S hS hface rho).toCone.val = rho.toCone.val :=
  (rfl)

/-- The rays coming from a subfan are exactly the ambient rays whose cones belong to it. -/
@[simp]
theorem range_subfanRayEmbedding :
    Set.range (Phi.subfanRayEmbedding S hS hface) = {rho | rho.toCone.val ∈ S} := by
  ext rho
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨tau, rfl⟩
    simpa only [subfan_cones, toCone_subfanRayEmbedding] using tau.toCone.property
  · intro h
    exact ⟨⟨⟨rho.toCone.val, by simpa only [subfan_cones] using h⟩, rho.property⟩,
      Subtype.ext (Subtype.ext rfl)⟩

end Subfan

section Simplicial

variable (Φ : Fan i)

/-- If `τ` is a cone whose rays are exactly `J`, then `τ` is their supremum. -/
theorem iSup_ray_toCone_eq_of_cone_rays_eq {J : Finset Φ.Ray} {τ : Φ.cones}
    (hτJ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J) : (⨆ ρ ∈ J, ρ.toCone.val) = τ.val := by
  refine le_antisymm (iSup₂_le fun ρ hρ ↦ Subtype.coe_le_coe.mpr ((hτJ ρ).mpr hρ)) ?_
  have h := Φ.isToricCone τ.property; rw [← ToricRay.iSup_toPointedCone h.fg h.salient]
  exact iSup_le fun ν ↦ (Fan.Ray.toCone_ofToricRay Φ τ ν).symm.trans_le <|
    le_biSup (fun ρ : Φ.Ray ↦ ρ.toCone.val) ((hτJ _).mp (Fan.Ray.toCone_ofToricRay_le Φ τ ν))

/-- The rays of a cone determine it in any fan. -/
theorem cone_eq_of_rays_eq {S : Set Φ.Ray} {σ τ : Φ.cones}
    (hσ : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ ↔ ρ ∈ S)
    (hτ : ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ S) : σ = τ :=
  le_antisymm (Φ.le_iff_forall_ray_le.mpr fun ρ h ↦ (hτ ρ).mpr ((hσ ρ).mp h))
    (Φ.le_iff_forall_ray_le.mpr fun ρ h ↦ (hσ ρ).mpr ((hτ ρ).mp h))

/-- On a simplicial fan, a finite set `J` of rays lies in a common cone iff `J` is the exact ray set
of some cone `τ` of `Φ`. -/
theorem IsSimplicial.exists_cone_forall_le_iff_exists_cone_rays_eq {Φ : Fan i} (hΦ : Φ.IsSimplicial)
    (J : Finset Φ.Ray) : (∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) ↔
      ∃ τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := ⟨fun ⟨σ, hσ⟩ ↦ by
    obtain ⟨τ, _, hτ⟩ :=
      Φ.exists_cone_rays_eq (Fan.isSimplicial_iff.mp hΦ σ.property) hσ
    exact ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, fun ρ hρ ↦ (hτ ρ).mpr hρ⟩⟩

/-- Rays lying in a common simplicial cone are the exact rays of a unique cone. -/
theorem IsSimplicial.existsUnique_cone_rays_eq_of_forall_le {Φ : Fan i} (hΦ : Φ.IsSimplicial)
    {J : Finset Φ.Ray} (hJ : ∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    ∃! τ : Φ.cones, ∀ ρ : Φ.Ray, ρ.toCone ≤ τ ↔ ρ ∈ J := by
  obtain ⟨τ, hτ⟩ := (hΦ.exists_cone_forall_le_iff_exists_cone_rays_eq J).mp hJ
  exact ⟨τ, hτ, fun _ h ↦ Φ.cone_eq_of_rays_eq (S := (J : Set Φ.Ray)) h hτ⟩

/-- On a simplicial fan, a finite ray set lies in a common cone iff they span a cone of `Φ`. -/
theorem IsSimplicial.exists_cone_forall_le_iff_iSup_mem_cones {Φ : Fan i} (hΦ : Φ.IsSimplicial)
    (J : Finset Φ.Ray) : (∃ σ : Φ.cones, ∀ ρ ∈ J, ρ.toCone ≤ σ) ↔
      (⨆ ρ ∈ J, ρ.toCone.val) ∈ Φ.cones := by
  constructor
  · rw [hΦ.exists_cone_forall_le_iff_exists_cone_rays_eq]
    rintro ⟨τ, hτ⟩
    exact (Φ.iSup_ray_toCone_eq_of_cone_rays_eq hτ).symm ▸ τ.property
  · intro h
    let τ : Φ.cones := ⟨_, h⟩
    exact ⟨τ, fun ρ hρ ↦ Subtype.mk_le_mk.mpr (le_biSup (fun r : Φ.Ray ↦ r.toCone.val) hρ)⟩

/-- A cone contains the image of a finite family of rays iff it contains every member. -/
theorem exists_cone_forall_le_univ_map_iff_forall (Φ : Fan i)
    {J : Type*} [Fintype J] (c : J ↪ Φ.Ray) :
    (∃ σ : Φ.cones, ∀ ρ ∈ Finset.univ.map c, ρ.toCone ≤ σ) ↔
      ∃ σ : Φ.cones, ∀ j, (c j).toCone ≤ σ := by
  simp

/-- On a simplicial fan, an embedded finite family of rays lies in a common cone iff its
supremum belongs to the fan. -/
theorem IsSimplicial.exists_cone_forall_le_univ_map_iff_iSup_mem_cones {Φ : Fan i}
    (hΦ : Φ.IsSimplicial)
    {J : Type*} [Fintype J] (c : J ↪ Φ.Ray) :
    (∃ σ : Φ.cones, ∀ ρ ∈ Finset.univ.map c, ρ.toCone ≤ σ) ↔
      (⨆ j, (c j).toCone.val) ∈ Φ.cones := by
  rw [hΦ.exists_cone_forall_le_iff_iSup_mem_cones, ← Finset.sup_eq_iSup, Finset.sup_map,
    Finset.sup_univ_eq_iSup, Function.comp_def]

/-- Rays lying in a common simplicial cone number at most the lattice rank. -/
theorem card_le_finrank_of_forall_le {Φ : Fan i} {J : Finset Φ.Ray}
    {σ : Φ.cones} (hσ : σ.val.IsSimplicial) (hle : ∀ ρ ∈ J, ρ.toCone ≤ σ) :
    J.card ≤ Module.finrank ℤ N := by
  have := Φ.lattice.finiteDimensional
  rw [← Φ.card_raySlice hle, Φ.lattice.finrank_eq]
  have := ToricRay.finite_of_fg (Φ.isToricCone σ.property).fg
  refine (Finset.card_le_natCard _).trans ?_
  have h := finrank_span_face_eq_card_rays_of_isSimplicial hσ
    ⟨σ.val, PointedCone.IsFaceOf.refl _⟩
  exact h.ge.trans (Submodule.finrank_le _)

end Simplicial

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanEquiv

variable {N N' N'' V V' V'' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] [Module ℝ V] [Module ℝ V']
  [Module ℝ V''] {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Phi : Fan i} {Psi : Fan i'} {Omega : Fan i''}

/-- A fan equivalence identifies the rays of the two fans by transporting their cones. -/
def rayEquiv (e : FanEquiv Phi Psi) : Phi.Ray ≃ Psi.Ray :=
  e.coneEquiv.toEquiv.subtypeEquiv fun sigma ↦ by
    simp only [OrderIso.coe_toEquiv, e.finrank_span_coneEquiv]

/-- The ray equivalence transports the underlying cone by the cone equivalence. -/
@[simp]
theorem toCone_rayEquiv (e : FanEquiv Phi Psi) (rho : Phi.Ray) :
    (e.rayEquiv rho).toCone = e.coneEquiv rho.toCone :=
  (rfl)

/-- The inverse ray equivalence is induced by the inverse fan equivalence. -/
@[simp]
theorem rayEquiv_symm (e : FanEquiv Phi Psi) : e.rayEquiv.symm = e.symm.rayEquiv := by
  simp only [rayEquiv, Equiv.subtypeEquiv_symm, ← coneEquiv_symm, OrderIso.toEquiv_symm]

/-- The identity fan equivalence induces the identity on rays. -/
@[simp]
theorem rayEquiv_refl (Phi : Fan i) : (FanEquiv.refl Phi).rayEquiv = Equiv.refl Phi.Ray := by
  apply Equiv.ext
  intro rho
  apply Subtype.ext
  simp only [toCone_rayEquiv, coneEquiv_refl, OrderIso.refl_apply, Equiv.refl_apply]

/-- Ray transport respects composition of fan equivalences. -/
@[simp]
theorem rayEquiv_trans (e : FanEquiv Phi Psi) (e' : FanEquiv Psi Omega) :
    (e.trans e').rayEquiv = e.rayEquiv.trans e'.rayEquiv := by
  simp only [rayEquiv, coneEquiv_trans]
  exact (Equiv.subtypeEquiv_trans _ _ _ _).symm

end TauCeti.Toric.FanEquiv
