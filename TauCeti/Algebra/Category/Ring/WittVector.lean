/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Sites.Whiskering
public import TauCeti.Algebra.Category.Ring.Perfect
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.MapEquiv
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Truncated.BaseChange

/-!
# Witt vectors as functors on commutative rings, and Witt vectors of sheaves of rings

This file makes `p`-typical Witt vectors `A ↦ W(A)` and Witt vectors of length `n`,
`A ↦ Wₙ(A)`, into endofunctors of `CommRingCat`, and shows that both preserve all small
limits (`PreservesLimitsOfSize.{w, v}` whenever `UnivLE.{v, u}`, as for Mathlib's limits in
`CommRingCat`). Since the Witt coordinates identify the underlying set of `W(A)` naturally with
`A ^ ℕ` (and that of `Wₙ(A)` with `A ^ n`), this follows from the fact that the forgetful
functor `CommRingCat ⥤ Type` preserves and reflects limits.

Composing with a functor that preserves limits preserves sheaves, so for every sheaf of
commutative rings `𝒪` on a site, `U ↦ W(𝒪(U))` and `U ↦ Wₙ(𝒪(U))` are again sheaves of
commutative rings (Mathlib's `CategoryTheory.sheafCompose`). For the structure sheaf of a scheme
`X` of characteristic `p` these are the sheaves `WO_X` and `WₙO_X` whose cohomology is the Witt
vector cohomology of Serre.

The file also provides the natural operations between these functors: the Witt vector
Frobenius `F : W ⟶ W`, the truncations `W ⟶ Wₙ` and `Wₘ ⟶ Wₙ` for `n ≤ m`, and the identification
`W₁ ≅ 𝟭` by the zeroth coordinate. The functor `W` is the limit of the tower of the `Wₙ`, and so,
for every sheaf of rings `𝒪`, the sheaf `W(𝒪)` is the limit of the sheaves `Wₙ(𝒪)`.

## Main definitions and results

* `CommRingCat.wittVector`, `CommRingCat.truncatedWittVector`: the functors `W` and `Wₙ`, with
  `PreservesLimitsOfSize` instances.
* `CommRingCat.isSheaf_comp_wittVector_comp_forget`,
  `CommRingCat.isSheaf_comp_truncatedWittVector_comp_forget`: `W(𝒪)` and `Wₙ(𝒪)` are sheaves of sets
  if `𝒪` is, on an arbitrary site.
* `CommRingCat.wittVectorFrobenius`, `CommRingCat.wittVectorTruncate`,
  `CommRingCat.truncatedWittVectorTruncate`: Frobenius and the truncations, as natural
  transformations.
* `CommRingCat.truncatedWittVectorOneIso`: `W₁ ≅ 𝟭`.
* `CommRingCat.truncatedWittVectorTower`, `CommRingCat.wittVectorCone`,
  `CommRingCat.isLimitWittVectorCone`: `W` is the limit of the tower `⋯ → W₂ → W₁ → W₀`.
* `CommRingCat.isPushout_truncatedWittVector_map`: `Wₙ` preserves pushouts of perfect rings in
  which `p = 0`, so its restriction to such rings preserves pushouts.
* `CategoryTheory.Sheaf.wittVectorCone`, `CategoryTheory.Sheaf.isLimitWittVectorCone`: for a sheaf
  of commutative rings `𝒪`, the sheaf `W(𝒪)` is the limit of the sheaves `Wₙ(𝒪)`.
* `TauCeti.PerfectFpRingCat.wittPresheaf`, `TauCeti.PerfectFpRingCat.truncatedWittPresheaf`: the
  presheaves `Spec A ↦ W(A)` and `Spec A ↦ Wₙ(A)` on perfect affine schemes, with their reductions
  `TauCeti.PerfectFpRingCat.wittReduction` and `TauCeti.PerfectFpRingCat.truncatedWittReduction`.

## References

* J.-P. Serre, *Sur la topologie des variétés algébriques en caractéristique p*, Symposium
  internacional de topología algebraica (1958), 24–53, §2.
* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2.
* The presheaves on perfect affine schemes are adapted from the W2 drafts in `dadaurs/TauCeti`,
  file `AlgebraicGeometry/Descent/Perfection/VStack/WittVector/PadicLift.lean` of
  `drafts/W2/final/TauCeti`, at commit `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace CommRingCat

variable (p : ℕ) [Fact p.Prime]

-- The body is exposed so that the rings `(wittVector p).obj A` are seen to be `W(A)`.
/-- The functor `A ↦ W(A)` of `p`-typical Witt vectors. -/
@[expose, simps obj map]
noncomputable def wittVector : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := of (WittVector p A)
  map f := ofHom (WittVector.map f.hom)
  map_id A := by ext1; exact WittVector.map_id A
  map_comp f g := by ext1; exact WittVector.map_comp f.hom g.hom

-- The body is exposed so that the rings `(truncatedWittVector p n).obj A` are seen to be `Wₙ(A)`.
/-- The functor `A ↦ Wₙ(A)` of `p`-typical Witt vectors of length `n`. -/
@[expose, simps obj map]
noncomputable def truncatedWittVector (n : ℕ) : CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := of (TruncatedWittVector p n A)
  map f := ofHom (TruncatedWittVector.map n f.hom)
  map_id _ := by ext1; exact TruncatedWittVector.map_id n
  map_comp f g := by ext1; exact TruncatedWittVector.map_comp n f.hom g.hom

/-- The Witt coordinates identify the underlying set of `W(A)` naturally with `ℕ → A`. -/
private noncomputable def wittVectorForgetIso :
    wittVector.{u} p ⋙ forget CommRingCat ≅
      forget CommRingCat ⋙ CategoryTheory.coyoneda.obj (op (ULift.{u} ℕ)) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (({
      toFun x n := x.coeff n.down
      invFun f := WittVector.mk p fun n ↦ f ⟨n⟩
      left_inv _ := rfl
      right_inv _ := rfl } : WittVector p A ≃ (ULift.{u} ℕ → A)).trans TypeCat.homEquiv.symm))
    fun f ↦ by
      ext x
      refine TypeCat.homEquiv.injective (funext fun n ↦ ?_)
      -- Both sides are the `n`-th Witt coordinate of `W(f) x`, written as functions.
      exact WittVector.map_coeff f.hom x n.down

/-- The Witt coordinates identify the underlying set of `Wₙ(A)` naturally with `Fin n → A`. -/
private noncomputable def truncatedWittVectorForgetIso (n : ℕ) :
    truncatedWittVector.{u} p n ⋙ forget CommRingCat ≅
      forget CommRingCat ⋙ CategoryTheory.coyoneda.obj (op (ULift.{u} (Fin n))) :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (({
      toFun x i := x.coeff i.down
      invFun f := TruncatedWittVector.mk p fun i ↦ f ⟨i⟩
      left_inv _ := rfl
      right_inv _ := rfl } : TruncatedWittVector p n A ≃ (ULift.{u} (Fin n) → A)).trans
        TypeCat.homEquiv.symm))
    fun f ↦ by
      ext x
      refine TypeCat.homEquiv.injective (funext fun i ↦ ?_)
      -- Both sides are the `i`-th Witt coordinate of `Wₙ(f) x`, written as functions.
      exact TruncatedWittVector.map_coeff n f.hom x i.down

/-- The Witt vector functor preserves limits: limits of commutative rings are computed on
underlying sets, where `W(A)` is `ℕ → A`. -/
instance [UnivLE.{v, u}] : PreservesLimitsOfSize.{w, v} (wittVector.{u} p) where
  preservesLimitsOfShape {J} _ :=
    have : PreservesLimitsOfShape J (wittVector.{u} p ⋙ forget CommRingCat) :=
      preservesLimitsOfShape_of_natIso (wittVectorForgetIso p).symm
    have : ReflectsLimitsOfShape J (forget CommRingCat.{u}) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat)

/-- The functor of Witt vectors of length `n` preserves limits: limits of commutative rings are
computed on underlying sets, where `Wₙ(A)` is `Fin n → A`. -/
instance (n : ℕ) [UnivLE.{v, u}] : PreservesLimitsOfSize.{w, v} (truncatedWittVector.{u} p n) where
  preservesLimitsOfShape {J} _ :=
    have : PreservesLimitsOfShape J (truncatedWittVector.{u} p n ⋙ forget CommRingCat) :=
      preservesLimitsOfShape_of_natIso (truncatedWittVectorForgetIso p n).symm
    have : ReflectsLimitsOfShape J (forget CommRingCat.{u}) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget CommRingCat)

section Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}}
  (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget CommRingCat))

include h𝒪

/-- If the presheaf of sets underlying a presheaf of commutative rings `𝒪` is a sheaf, then so is
the one underlying `W(𝒪)`. The site is arbitrary: unlike for sheaves of rings, no smallness is
needed. -/
theorem isSheaf_comp_wittVector_comp_forget :
    Presheaf.IsSheaf J (𝒪 ⋙ wittVector p ⋙ forget CommRingCat) :=
  (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft 𝒪 (wittVectorForgetIso p))).2
    (Presheaf.isSheaf_comp_of_isSheaf J (𝒪 ⋙ forget CommRingCat)
      (CategoryTheory.coyoneda.obj (op (ULift.{u} ℕ))) h𝒪)

/-- If the presheaf of sets underlying a presheaf of commutative rings `𝒪` is a sheaf, then so is
the one underlying `Wₙ(𝒪)`. The site is arbitrary: unlike for sheaves of rings, no smallness is
needed. -/
theorem isSheaf_comp_truncatedWittVector_comp_forget (n : ℕ) :
    Presheaf.IsSheaf J (𝒪 ⋙ truncatedWittVector p n ⋙ forget CommRingCat) :=
  (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft 𝒪 (truncatedWittVectorForgetIso p n))).2
    (Presheaf.isSheaf_comp_of_isSheaf J (𝒪 ⋙ forget CommRingCat)
      (CategoryTheory.coyoneda.obj (op (ULift.{u} (Fin n)))) h𝒪)

end Sheaf

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The Witt vector Frobenius `F : W(A) → W(A)`, natural in `A`. -/
@[expose, simps]
noncomputable def wittVectorFrobenius : wittVector.{u} p ⟶ wittVector p where
  app _ := ofHom WittVector.frobenius
  naturality _ _ f := by ext1; exact RingHom.ext fun x ↦ (WittVector.map_frobenius f.hom x).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The truncation `W(A) → Wₙ(A)`, natural in `A`. -/
@[expose, simps]
noncomputable def wittVectorTruncate (n : ℕ) : wittVector.{u} p ⟶ truncatedWittVector p n where
  app _ := ofHom (WittVector.truncate n)
  naturality _ _ f := by
    ext1; exact RingHom.ext fun x ↦ (TruncatedWittVector.map_wittVector_truncate n f.hom x).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The truncation `Wₘ(A) → Wₙ(A)` for `n ≤ m`, natural in `A`. -/
@[expose, simps]
noncomputable def truncatedWittVectorTruncate {m n : ℕ} (h : n ≤ m) :
    truncatedWittVector.{u} p m ⟶ truncatedWittVector p n where
  app _ := ofHom (TruncatedWittVector.truncate h)
  naturality _ _ f := by
    ext1; exact RingHom.ext fun x ↦ (TruncatedWittVector.map_truncate h f.hom x).symm

/-- Witt vectors of length one are the identity functor: `W₁(A) ≅ A` by the zeroth Witt
coordinate. -/
noncomputable def truncatedWittVectorOneIso : truncatedWittVector.{u} p 1 ≅ 𝟭 CommRingCat :=
  NatIso.ofComponents (fun A ↦ (TruncatedWittVector.oneEquiv p A).toCommRingCatIso) fun f ↦ by
    ext (x : TruncatedWittVector p 1 _)
    -- The components have type `of (TruncatedWittVector p 1 A) ≅ of A`, which is only
    -- definitionally `(truncatedWittVector p 1).obj A ≅ (𝟭 _).obj A`, so the composites in the goal
    -- are not type-correct at reducible transparency and `hom_comp`/`truncatedWittVector_map`
    -- cannot rewrite them. We restate the goal as the equation of ring elements it unfolds to.
    change TruncatedWittVector.oneEquiv p _ (TruncatedWittVector.map 1 f.hom x) =
      f.hom (TruncatedWittVector.oneEquiv p _ x)
    simp only [TruncatedWittVector.oneEquiv_apply, TruncatedWittVector.map_coeff]

/-- The isomorphism `W₁(A) ≅ A` is the zeroth Witt coordinate. Not `@[simp]`: its codomain
is `(𝟭 CommRingCat).obj A`, which `simp` rewrites in the type of the coercion first. -/
theorem truncatedWittVectorOneIso_hom_app_apply (A : CommRingCat.{u})
    (x : TruncatedWittVector p 1 A) :
    (truncatedWittVectorOneIso p).hom.app A x = x.coeff 0 :=
  TruncatedWittVector.oneEquiv_apply x

/-- The inverse of the isomorphism `W₁(A) ≅ A` sends `a` to the Witt vector of length one with
zeroth coordinate `a`. Not `@[simp]`, for the same reason as
`truncatedWittVectorOneIso_hom_app_apply`. -/
theorem truncatedWittVectorOneIso_inv_app_apply_coeff (A : CommRingCat.{u}) (a : A) :
    TruncatedWittVector.coeff (p := p) 0 ((truncatedWittVectorOneIso p).inv.app A a) = a :=
  TruncatedWittVector.oneEquiv_symm_apply_coeff a

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The tower `⋯ → W₂ → W₁ → W₀` of truncated Witt vector functors and truncations. -/
@[expose, simps]
noncomputable def truncatedWittVectorTower : ℕᵒᵖ ⥤ CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj n := truncatedWittVector p n.unop
  map f := truncatedWittVectorTruncate p (leOfHom f.unop)
  map_id n := by
    ext A : 2
    exact hom_ext (TruncatedWittVector.truncate_refl (p := p) (A := A) _)
  map_comp f g := by
    ext A : 2
    exact hom_ext (TruncatedWittVector.truncate_comp (p := p) (R := A)
      (leOfHom g.unop) (leOfHom f.unop)).symm

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it.
/-- The functor `W` with the truncations `W ⟶ Wₙ`, as a cone over the tower of truncated Witt
vector functors. -/
@[expose, simps]
noncomputable def wittVectorCone : Cone (truncatedWittVectorTower.{u} p) where
  pt := wittVector p
  π :=
    { app n := wittVectorTruncate p n.unop
      naturality _ _ f := by
        ext A : 2
        exact hom_ext
          (TruncatedWittVector.truncate_comp_wittVector_truncate (p := p) (R := A)
            (leOfHom f.unop)).symm }

/-- The legs of a cone over the tower of truncated Witt vector rings of `A` are compatible with
truncation. -/
private theorem truncate_comp_π_app {A : CommRingCat.{u}}
    (s : Cone (truncatedWittVectorTower p ⋙ (evaluation _ _).obj A)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (TruncatedWittVector.truncate hk).comp (s.π.app (op k₂)).hom = (s.π.app (op k₁)).hom :=
  congr(($(s.w (homOfLE hk).op)).hom)

/-- `W(A)` is the limit of the truncated Witt vector rings `Wₙ(A)`. This is the universal
property `WittVector.lift` of Witt vectors as an inverse limit. -/
noncomputable def isLimitMapConeEvaluationWittVectorCone (A : CommRingCat.{u}) :
    IsLimit (((evaluation _ _).obj A).mapCone (wittVectorCone p)) where
  lift s := ofHom (WittVector.lift _ fun _ _ ↦ truncate_comp_π_app p s)
  fac s n := hom_ext (WittVector.truncate_comp_lift (n := n.unop) fun _ _ ↦ truncate_comp_π_app p s)
  uniq s m hm := hom_ext (WittVector.lift_unique (fun _ _ ↦ truncate_comp_π_app p s) m.hom
    fun k ↦ congr(($(hm (op k))).hom)).symm

/-- The functor `W` is the limit of the tower of truncated Witt vector functors `Wₙ`. -/
noncomputable def isLimitWittVectorCone : IsLimit (wittVectorCone.{u} p) :=
  evaluationJointlyReflectsLimits _ (isLimitMapConeEvaluationWittVectorCone p)

section Perfect

open TauCeti TensorProduct

variable {p}

/-- For algebras `B` and `C` over `A`, all perfect with `p = 0`, the functor `Wₙ` preserves the
pushout `B ⊗[A] C`. -/
private theorem isPushout_truncatedWittVector_map_tensorProduct {A B C : Type u} [CommRing A]
    [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] (hA : isPerfectFpAlgebra p (of A))
    (hB : isPerfectFpAlgebra p (of B)) (hC : isPerfectFpAlgebra p (of C)) (n : ℕ) :
    IsPushout ((truncatedWittVector p n).map (ofHom (algebraMap A B)))
      ((truncatedWittVector p n).map (ofHom (algebraMap A C)))
      ((truncatedWittVector p n).map
        (ofHom (Algebra.TensorProduct.includeLeftRingHom (R := A) (A := B) (B := C))))
      ((truncatedWittVector p n).map
        (ofHom (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C)).toRingHom)) := by
  have : PerfectRing A p := (isPerfectFpAlgebra_iff.1 hA).1
  have : PerfectRing B p := (isPerfectFpAlgebra_iff.1 hB).1
  have : PerfectRing C p := (isPerfectFpAlgebra_iff.1 hC).1
  let := (TruncatedWittVector.map (p := p) n (algebraMap A B)).toAlgebra
  let := (TruncatedWittVector.map (p := p) n (algebraMap A C)).toAlgebra
  let := (TruncatedWittVector.map (p := p) n (algebraMap A (B ⊗[A] C))).toAlgebra
  let i₁ : TruncatedWittVector p n B →ₐ[TruncatedWittVector p n A]
      TruncatedWittVector p n (B ⊗[A] C) :=
    { TruncatedWittVector.map n (algebraMap B (B ⊗[A] C)) with
      commutes' r := (RingHom.congr_fun (TruncatedWittVector.map_comp n _ _) r).symm }
  let i₂ : TruncatedWittVector p n C →ₐ[TruncatedWittVector p n A]
      TruncatedWittVector p n (B ⊗[A] C) :=
    { TruncatedWittVector.map n
        (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C)).toRingHom with
      commutes' r := by
        simp [RingHom.algebraMap_toAlgebra, ← RingHom.comp_apply, ← TruncatedWittVector.map_comp] }
  have hθ := TruncatedWittVector.bijective_productMap (isPerfectFpAlgebra_iff.1 hA).2 rfl rfl
    (i₁ := i₁) (i₂ := i₂) (fun _ ↦ rfl) (fun _ ↦ rfl)
  -- The square is the pushout square of `Wₙ(B) ⊗[Wₙ(A)] Wₙ(C)`. The two `rfl`s hold because the
  -- algebra structures were defined by the maps `Wₙ(A) → Wₙ(B)` and `Wₙ(A) → Wₙ(C)`.
  refine (isPushout_tensorProduct (TruncatedWittVector p n A) (TruncatedWittVector p n B)
    (TruncatedWittVector p n C)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (RingEquiv.ofBijective _ hθ).toCommRingCatIso (by simp; rfl) (by simp; rfl) ?_ ?_
  · ext x
    exact Algebra.TensorProduct.productMap_left_apply i₁ i₂ x
  · ext x
    exact Algebra.TensorProduct.productMap_right_apply i₁ i₂ x

/-- **`Wₙ` preserves pushouts of perfect rings in which `p = 0`.** The zero ring is allowed. -/
theorem isPushout_truncatedWittVector_map {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ D} {inr : C ⟶ D} (h : IsPushout f g inl inr) (hA : isPerfectFpAlgebra p A)
    (hB : isPerfectFpAlgebra p B) (hC : isPerfectFpAlgebra p C) (n : ℕ) :
    IsPushout ((truncatedWittVector p n).map f) ((truncatedWittVector p n).map g)
      ((truncatedWittVector p n).map inl) ((truncatedWittVector p n).map inr) := by
  algebraize [f.hom, g.hom]
  have hT := isPushout_tensorProduct A B C
  have h' := isPushout_truncatedWittVector_map_tensorProduct hA hB hC n
  have := (hT.preservesColimit_span_iff (F := truncatedWittVector p n)).2 h'
  exact IsPushout.map (truncatedWittVector p n) h

/-- The functor `Wₙ` preserves pushouts on the category of perfect rings in which `p = 0`. -/
instance (n : ℕ) :
    PreservesColimitsOfShape WalkingSpan
      ((isPerfectFpAlgebra.{u} p).ι ⋙ truncatedWittVector p n) :=
  preservesColimitsOfShape_walkingCospan_of_forall_isPushout fun _ _ _ f g _ ↦
    ⟨_, _, _, .of_hasPushout f g, isPushout_truncatedWittVector_map
      (IsPushout.map (isPerfectFpAlgebra p).ι (.of_hasPushout f g)) (ObjectProperty.prop_ι_obj _ _)
      (ObjectProperty.prop_ι_obj _ _) (ObjectProperty.prop_ι_obj _ _) n⟩

end Perfect

end CommRingCat

namespace CategoryTheory.Sheaf

variable (p : ℕ) [Fact p.Prime] {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (CommRingCat.wittVector.{u} p)]
  [∀ n, J.HasSheafCompose (CommRingCat.truncatedWittVector.{u} p n)]

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it, and so are the
-- identifications of the tower for the structure sheaf of a scheme with the scheme-level sheaves.
/-- The tower `⋯ → W₂(𝒪) → W₁(𝒪) → W₀(𝒪)` of sheaves of truncated Witt vectors of a sheaf of
commutative rings `𝒪`. -/
@[expose, simps]
noncomputable def truncatedWittVectorTower (𝒪 : Sheaf J CommRingCat.{u}) :
    ℕᵒᵖ ⥤ Sheaf J CommRingCat.{u} where
  obj n := (sheafCompose J (CommRingCat.truncatedWittVector p n.unop)).obj 𝒪
  map f := (sheafCompose_map J (CommRingCat.truncatedWittVectorTruncate p (leOfHom f.unop))).app 𝒪
  map_id n := by
    ext U : 3
    exact congr_app ((CommRingCat.truncatedWittVectorTower p).map_id n) (𝒪.obj.obj U)
  map_comp f g := by
    ext U : 3
    exact congr_app ((CommRingCat.truncatedWittVectorTower p).map_comp f g) (𝒪.obj.obj U)

-- The body is exposed: the `@[simps]` lemmas are proved by `rfl`, which needs it, and so are the
-- identifications of the cone for the structure sheaf of a scheme with `WO_X` and its truncations.
/-- The sheaf `W(𝒪)` of Witt vectors of a sheaf of commutative rings `𝒪`, with its truncations,
as a cone over the tower of sheaves `Wₙ(𝒪)`. -/
@[expose, simps]
noncomputable def wittVectorCone (𝒪 : Sheaf J CommRingCat.{u}) :
    Cone (truncatedWittVectorTower p 𝒪) where
  pt := (sheafCompose J (CommRingCat.wittVector p)).obj 𝒪
  π :=
    { app n := (sheafCompose_map J (CommRingCat.wittVectorTruncate p n.unop)).app 𝒪
      naturality _ _ f := by
        ext U : 3
        simp only [Functor.const_obj_map]
        exact (congr_app ((CommRingCat.wittVectorCone p).w f) (𝒪.obj.obj U)).symm }

/-- The sheaf `W(𝒪)` of Witt vectors of a sheaf of commutative rings `𝒪` is the limit of the
sheaves `Wₙ(𝒪)` of truncated Witt vectors. -/
noncomputable def isLimitWittVectorCone (𝒪 : Sheaf J CommRingCat.{u}) :
    IsLimit (wittVectorCone p 𝒪) :=
  isLimitOfReflects (sheafToPresheaf J CommRingCat.{u}) <|
    evaluationJointlyReflectsLimits _ fun U ↦
      CommRingCat.isLimitMapConeEvaluationWittVectorCone p (𝒪.obj.obj U)

end CategoryTheory.Sheaf

namespace TauCeti.PerfectFpRingCat

variable (p : ℕ)

variable [Fact p.Prime]

/-- The presheaf of rings `Spec A ↦ W(A)` on perfect affine schemes. -/
noncomputable abbrev wittPresheaf : (PerfectFpRingCat.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  structurePresheaf p ⋙ CommRingCat.wittVector p

/-- The presheaf of rings `Spec A ↦ W_m(A)` on perfect affine schemes. -/
noncomputable abbrev truncatedWittPresheaf (m : ℕ) :
    (PerfectFpRingCat.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  structurePresheaf p ⋙ CommRingCat.truncatedWittVector p m

/-- The reduction `W(A) → A`, the zeroth coordinate, as a morphism of presheaves of rings. -/
noncomputable def wittReduction : wittPresheaf.{u} p ⟶ structurePresheaf p where
  app _ := CommRingCat.ofHom WittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact WittVector.map_coeff ((structurePresheaf p).map f).hom x 0

/-- The reduction `W_m(A) → A`, the zeroth coordinate, as a morphism of presheaves of rings. -/
noncomputable def truncatedWittReduction (m : ℕ) [NeZero m] :
    truncatedWittPresheaf.{u} p m ⟶ structurePresheaf p where
  app _ := CommRingCat.ofHom TruncatedWittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact TruncatedWittVector.constantCoeff_map ((structurePresheaf p).map f).hom x

@[simp]
theorem wittReduction_app_hom (Y : (PerfectFpRingCat.{u} p)ᵒᵖᵒᵖ) :
    ((wittReduction p).app Y).hom = WittVector.constantCoeff := (rfl)

@[simp]
theorem truncatedWittReduction_app_hom (m : ℕ) [NeZero m] (Y : (PerfectFpRingCat.{u} p)ᵒᵖᵒᵖ) :
    ((truncatedWittReduction p m).app Y).hom = TruncatedWittVector.constantCoeff := (rfl)

end TauCeti.PerfectFpRingCat
