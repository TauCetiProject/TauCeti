/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous

/-!
# The structure sheaf of the big fpqc site and the sheaves `𝔾_a`, `𝔾_m`, `μ_n`

For a scheme `S`, the big fpqc site over `S` is the category `Over S` of `S`-schemes with the
topology `Scheme.fpqcTopology.over S`. This file constructs its structure sheaf
`T ↦ Γ(T, O_T)` and the three basic sheaves of abelian groups built from it:

* the additive group `𝔾_a : T ↦ Γ(T, O_T)`;
* the multiplicative group `𝔾_m : T ↦ Γ(T, O_T)ˣ`, written additively;
* the sheaf of `n`-th roots of unity `μ_n : T ↦ {t ∈ Γ(T, O_T)ˣ | tⁿ = 1}`, for every `n`.

The sheaf property of `T ↦ Γ(T, O_T)` comes from representability: ring maps `R ⟶ Γ(T, O_T)`
are morphisms `T ⟶ Spec R`, so for every subcanonical topology on schemes, in particular the
fpqc topology, the global sections functor is a sheaf of commutative rings. The sheaves `𝔾_a`
and `𝔾_m` are obtained by composing with limit-preserving functors, and `μ_n` is the kernel of
the `n`-th power map `𝔾_m ⟶ 𝔾_m` (`isLimitMuKernelFork`). The sheaf `μ_n` is defined for
every `n`, not only for `n` invertible on `S`. For every topology `J` on schemes coarser than the
fpqc topology, `μ_n`, regarded as a sheaf for `J`, is still the kernel of the `n`-th power map
(`isLimitMuKernelForkMap`), because regarding an fpqc sheaf as a `J`-sheaf preserves finite limits.

## Main declarations

* `CategoryTheory.GrothendieckTopology.isSheaf_Γ`: `Γ` is a sheaf for every subcanonical topology.
* `AlgebraicGeometry.Scheme.bigStructureSheaf`: the sheaf of commutative rings `T ↦ Γ(T, O_T)`
  on the big fpqc site over `S`, and `AlgebraicGeometry.Scheme.bigRingCatSheaf`, the same sheaf
  as a sheaf of rings, over which sheaves of modules on the big site are defined.
* `AlgebraicGeometry.Scheme.Ga`, `AlgebraicGeometry.Scheme.Gm`, `AlgebraicGeometry.Scheme.mu`:
  the sheaves `𝔾_a`, `𝔾_m` and `μ_n`.
* `AlgebraicGeometry.Scheme.gaObjSpecEquiv`, `AlgebraicGeometry.Scheme.gmObjSpecEquiv`,
  `AlgebraicGeometry.Scheme.muObjSpecEquiv`: the values `R`, `Rˣ` and `μ_n(R)` of `𝔾_a`, `𝔾_m`
  and `μ_n` on an affine `S`-scheme `Spec R`.
* `AlgebraicGeometry.Scheme.powHom`: the `n`-th power map of `𝔾_m`.
* `AlgebraicGeometry.Scheme.powHom_eq_nsmul_id` identifies this map with `n` times the identity.
* `AlgebraicGeometry.Scheme.isLimitMuKernelFork`: `μ_n` is the kernel of `powHom`.
* `AlgebraicGeometry.Scheme.isLimitMuKernelForkMap`: the same holds for every topology coarser
  than the fpqc topology, such as the étale topology.
* `AlgebraicGeometry.Scheme.muPow`, `AlgebraicGeometry.Scheme.muIncl`: for `k ∣ m * n`, the map
  `μ_k ⟶ μ_n`, `ζ ↦ ζ ^ m`, and for `n ∣ k`, the inclusion `μ_n ⟶ μ_k`, with their composition
  laws.
* `AlgebraicGeometry.Scheme.GmOverMapPullbackIso`, `AlgebraicGeometry.Scheme.muOverMapPullbackIso`:
  for `f : T ⟶ S`, the restrictions of `𝔾_m` and `μ_n` of `S` to the big site of `T` are `𝔾_m` and
  `μ_n` of `T`, compatibly with `muToGm` and `powHom`.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK)
-/

public section

open CategoryTheory Limits Opposite

universe u

open AlgebraicGeometry

/-- Ring maps `R ⟶ Γ(T, ⊤)` correspond naturally in `T` to morphisms `T ⟶ Spec R`: the global
sections functor composed with `Hom(R, -)` is represented by `Spec R`. -/
noncomputable def CommRingCat.ΓCompCoyonedaIso (R : CommRingCat.{u}) :
    Scheme.Γ ⋙ CategoryTheory.coyoneda.obj (op R) ≅ yoneda.obj (Spec R) :=
  NatIso.ofComponents
    (fun T ↦ Equiv.toIso <| (opEquiv _ _).symm.trans <| ΓSpec.adjunction.homEquiv T.unop (op R))
    (fun f ↦ by
      ext φ
      exact ΓSpec.adjunction.homEquiv_naturality_left f.unop φ.op)

/-- The global sections functor `T ↦ Γ(T, ⊤)` is a sheaf of commutative rings for every
subcanonical topology on schemes. -/
theorem CategoryTheory.GrothendieckTopology.isSheaf_Γ (J : GrothendieckTopology Scheme.{u})
    [J.Subcanonical] : Presheaf.IsSheaf J Scheme.Γ := fun R ↦
  Presieve.isSheaf_iso J R.ΓCompCoyonedaIso.symm
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The structure sheaf `T ↦ Γ(T, O_T)` of the big fpqc site over `S`, as a sheaf of commutative
rings. It is the restriction to `Over S` of the global sections sheaf on all schemes. -/
@[expose]
noncomputable def bigStructureSheaf : Sheaf (fpqcTopology.over S) CommRingCat.{u} :=
  (fpqcTopology.overPullback CommRingCat.{u} S).obj ⟨Scheme.Γ, fpqcTopology.isSheaf_Γ⟩

@[simp]
lemma bigStructureSheaf_obj (T : Over S) :
    (bigStructureSheaf S).obj.obj (op T) = Γ(T.left, ⊤) := rfl

@[simp]
lemma bigStructureSheaf_map {T T' : Over S} (f : T ⟶ T') :
    (bigStructureSheaf S).obj.map f.op = f.left.appTop := rfl

/-- The structure sheaf `T ↦ Γ(T, O_T)` of the big fpqc site over `S`, as a sheaf of rings. This is
the ring over which sheaves of modules on the big site are defined. -/
@[expose]
noncomputable def bigRingCatSheaf : Sheaf (fpqcTopology.over S) RingCat.{u} :=
  (sheafCompose (fpqcTopology.over S) (forget₂ CommRingCat.{u} RingCat.{u})).obj
    (bigStructureSheaf S)

lemma bigRingCatSheaf_obj (T : Over S) :
    (bigRingCatSheaf S).obj.obj (op T) = (forget₂ CommRingCat RingCat).obj Γ(T.left, ⊤) :=
  rfl

lemma bigRingCatSheaf_map {T T' : Over S} (f : T ⟶ T') :
    (bigRingCatSheaf S).obj.map f.op = (forget₂ CommRingCat RingCat).map f.left.appTop :=
  rfl

/-- The value of the big structure sheaf on an affine `S`-scheme `Spec R` is the ring `R`. -/
noncomputable def bigStructureSheafObjSpecIso (R : CommRingCat.{u}) (h : Spec R ⟶ S) :
    (bigStructureSheaf S).obj.obj (op (Over.mk h)) ≅ R :=
  Scheme.ΓSpecIso R

/-- The value of the big structure sheaf on an affine `S`-scheme `Spec R` is the ring `R`, as a
ring equivalence on the scalar ring `bigRingCatSheaf S` of the modules over the big site. -/
noncomputable def bigRingCatSheafObjSpecRingEquiv (R : CommRingCat.{u}) (h : Spec R ⟶ S) :
    (bigRingCatSheaf S).obj.obj (op (Over.mk h)) ≃+* R :=
  -- By `bigRingCatSheaf_obj` (`rfl`), the scalar ring is the ring of the big structure sheaf.
  (bigStructureSheafObjSpecIso S R h).commRingCatIsoToRingEquiv

@[simp]
lemma bigRingCatSheafObjSpecRingEquiv_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (a : Γ(Spec R, ⊤)) : bigRingCatSheafObjSpecRingEquiv S R h a = (Scheme.ΓSpecIso R).hom a :=
  (rfl)

@[simp]
lemma bigRingCatSheafObjSpecRingEquiv_symm_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S) (r : R) :
    (bigRingCatSheafObjSpecRingEquiv S R h).symm r = (Scheme.ΓSpecIso R).inv r :=
  (rfl)

/-- The additive group `𝔾_a : T ↦ Γ(T, O_T)` on the big fpqc site over `S`: the underlying
sheaf of abelian groups of the big structure sheaf. -/
@[expose]
noncomputable def Ga : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} where
  obj := (bigStructureSheaf S).obj ⋙ forget₂ CommRingCat RingCat ⋙
    forget₂ RingCat AddCommGrpCat
  property := by
    -- Pin the limit size `{u, u + 1}` of the site; elaborating the instance inline unifies it
    -- with `PreservesLimits` at the wrong universe.
    have : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget CommMonCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget CommMonCat.{u}) <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat.{u} CommMonCat.{u})
        (bigStructureSheaf S).property

lemma Ga_obj (T : Over S) :
    (Ga S).obj.obj (op T) = AddCommGrpCat.of Γ(T.left, ⊤) := rfl

@[simp]
lemma Ga_map_apply {T T' : Over S} (f : T ⟶ T') (a : Γ(T'.left, ⊤)) :
    (Ga S).obj.map f.op a = f.left.appTop a := rfl

/-- The value of `𝔾_a` on an affine `S`-scheme `Spec R` is the additive group of `R`. -/
noncomputable def gaObjSpecEquiv (R : CommRingCat.{u}) (h : Spec R ⟶ S) :
    (Ga S).obj.obj (op (Over.mk h)) ≃+ R :=
  -- By `Ga_obj` (`rfl`), the value of `𝔾_a` is the additive group of the big structure sheaf.
  (bigRingCatSheafObjSpecRingEquiv S R h).toAddEquiv

@[simp]
lemma gaObjSpecEquiv_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S) (a : Γ(Spec R, ⊤)) :
    gaObjSpecEquiv S R h a = (Scheme.ΓSpecIso R).hom a := (rfl)

@[simp]
lemma gaObjSpecEquiv_symm_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S) (r : R) :
    (gaObjSpecEquiv S R h).symm r = (Scheme.ΓSpecIso R).inv r := (rfl)

/-- Under `gaObjSpecEquiv`, restricting `𝔾_a` along a morphism of affine `S`-schemes induced by
a ring map `f` applies `f`. -/
lemma gaObjSpecEquiv_map_apply {R R' : CommRingCat.{u}} {h : Spec R ⟶ S} {h' : Spec R' ⟶ S}
    (g : Over.mk h' ⟶ Over.mk h) (f : R ⟶ R') (hg : g.left = Spec.map f)
    (a : Γ(Spec R, ⊤)) :
    gaObjSpecEquiv S R' h' ((Ga S).obj.map g.op a) = f (gaObjSpecEquiv S R h a) := by
  rw [Ga_map_apply, gaObjSpecEquiv_apply, gaObjSpecEquiv_apply, hg, ← CommRingCat.comp_apply,
    ΓSpecIso_naturality, CommRingCat.comp_apply]

/-- The multiplicative group `𝔾_m : T ↦ Γ(T, O_T)ˣ` on the big fpqc site over `S`, written
additively so that it is a sheaf of abelian groups. -/
@[expose]
noncomputable def Gm : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} where
  obj := (bigStructureSheaf S).obj ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
    CommGrpCat.toAddCommGrp
  property := by
    -- As for `Ga`, pin the limit size `{u, u + 1}` of the site.
    have : PreservesLimitsOfSize.{u, u + 1} (CategoryTheory.forget CommGrpCat.{u}) :=
      inferInstance
    exact Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ (CategoryTheory.forget CommGrpCat.{u}) <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ CommMonCat.units.{u} <|
      Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat.{u} CommMonCat.{u})
        (bigStructureSheaf S).property

lemma Gm_obj (T : Over S) :
    (Gm S).obj.obj (op T) = AddCommGrpCat.of (Additive Γ(T.left, ⊤)ˣ) := rfl

@[simp]
lemma Gm_map_apply {T T' : Over S} (f : T ⟶ T') (u : Additive Γ(T'.left, ⊤)ˣ) :
    (Gm S).obj.map f.op u = Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) := rfl

/-- The value of `𝔾_m` on an affine `S`-scheme `Spec R` is the unit group of `R`, written
additively. -/
noncomputable def gmObjSpecEquiv (R : CommRingCat.{u}) (h : Spec R ⟶ S) :
    (Gm S).obj.obj (op (Over.mk h)) ≃+ Additive Rˣ :=
  -- By `Gm_obj` (`rfl`), the value of `𝔾_m` on `Spec R` is `Additive Γ(Spec R, ⊤)ˣ`.
  (MulEquiv.toAdditive (Units.mapEquiv (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv) :
    Additive Γ(Spec R, ⊤)ˣ ≃+ Additive Rˣ)

@[simp]
lemma coe_gmObjSpecEquiv_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (u : Additive Γ(Spec R, ⊤)ˣ) :
    ((gmObjSpecEquiv S R h u).toMul : R) = (Scheme.ΓSpecIso R).hom (u.toMul : Γ(Spec R, ⊤)) :=
  (rfl)

@[simp]
lemma coe_gmObjSpecEquiv_symm_apply (R : CommRingCat.{u}) (h : Spec R ⟶ S) (u : Additive Rˣ) :
    (Additive.toMul (α := Γ(Spec R, ⊤)ˣ) ((gmObjSpecEquiv S R h).symm u) :
      Γ(Spec R, ⊤)) = (Scheme.ΓSpecIso R).inv (u.toMul : R) :=
  (rfl)

/-- Under `gmObjSpecEquiv`, restricting `𝔾_m` along a morphism of affine `S`-schemes induced by
`f : R ⟶ R'` is `f` on units. -/
lemma coe_gmObjSpecEquiv_map_apply {R R' : CommRingCat.{u}} {h : Spec R ⟶ S} {h' : Spec R' ⟶ S}
    (g : Over.mk h' ⟶ Over.mk h) (f : R ⟶ R') (hg : g.left = Spec.map f)
    (u : Additive Γ(Spec R, ⊤)ˣ) :
    ((gmObjSpecEquiv S R' h' ((Gm S).obj.map g.op u)).toMul : R') =
      f ((gmObjSpecEquiv S R h u).toMul : R) := by
  rw [Gm_map_apply, coe_gmObjSpecEquiv_apply, coe_gmObjSpecEquiv_apply, toMul_ofMul,
    Units.coe_map]
  exact (congr((ΓSpecIso R').hom ($(hg).appTop (u.toMul : Γ(Spec R, ⊤))))).trans
    congr($(ΓSpecIso_naturality f) (u.toMul : Γ(Spec R, ⊤)))

/-- The `n`-th power map `𝔾_m ⟶ 𝔾_m`, `t ↦ tⁿ`. In the additive notation of `Gm` it is
multiplication by `n`. -/
noncomputable def powHom (n : ℕ) : Gm S ⟶ Gm S where
  hom :=
    { app T := AddCommGrpCat.ofHom (powMonoidHom n).toAdditive
      naturality T T' f := by
        ext u
        exact (map_pow (Units.map f.unop.left.appTop.hom.toMonoidHom)
          (Additive.toMul (α := Γ(T.unop.left, ⊤)ˣ) u) n).symm }

@[simp]
lemma powHom_app_apply (n : ℕ) (T : Over S) (u : Additive Γ(T.left, ⊤)ˣ) :
    (powHom S n).hom.app (op T) u = Additive.ofMul (u.toMul ^ n) := (rfl)

-- The section calculation is adapted from Tau Ceti PR #64801.
/-- Power maps are multiples of the identity on the abelian sheaf of units. -/
lemma powHom_eq_nsmul_id (n : ℕ) : powHom S n = n • 𝟙 (Gm S) := by
  apply (sheafToPresheaf _ _).map_injective
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  ext T x
  rw [NatTrans.app_nsmul, NatTrans.id_app, AddCommGrpCat.hom_nsmul, AddMonoidHom.smul_apply,
    AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
  exact (powHom_app_apply S n T.unop x).trans
    ((ofMul_pow n _).trans (congrArg (n • ·) (ofMul_toMul _)))

/-- The first power map of `𝔾_m` is the identity. -/
@[simp]
lemma powHom_one : powHom S 1 = 𝟙 (Gm S) := by
  rw [powHom_eq_nsmul_id, one_smul]

/-- Power maps of `𝔾_m` compose by multiplying the exponents. -/
lemma powHom_mul (m n : ℕ) : powHom S (m * n) = powHom S m ≫ powHom S n := by
  rw [powHom_eq_nsmul_id, powHom_eq_nsmul_id, powHom_eq_nsmul_id, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.comp_id, mul_smul]

/-- On an affine test scheme `Spec R`, the `n`-th power map of `𝔾_m` is `u ↦ uⁿ` on `Rˣ`,
which is multiplication by `n` in additive notation. -/
lemma gmObjSpecEquiv_powHom_app (n : ℕ) (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (u : (Gm S).obj.obj (op (Over.mk h))) :
    gmObjSpecEquiv S R h ((powHom S n).hom.app _ u) = n • gmObjSpecEquiv S R h u :=
  map_nsmul (gmObjSpecEquiv S R h) n u

/-- The presheaf `T ↦ μ_n(Γ(T, O_T))` underlying `mu S n`. -/
@[expose]
noncomputable def muPresheaf (n : ℕ) : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (Additive (rootsOfUnity n Γ(T.unop.left, ⊤)))
  map f := AddCommGrpCat.ofHom (restrictRootsOfUnity f.unop.left.appTop.hom n).toAdditive
  -- `appTop` of an identity or a composite is definitionally the identity or the composite.
  map_id T := by
    ext u
    exact Subtype.ext (Units.ext rfl)
  map_comp f g := by
    ext u
    exact Subtype.ext (Units.ext rfl)

/-- The inclusion of `n`-th roots of unity into units, as a map of presheaves. -/
noncomputable def muPresheafι (n : ℕ) : muPresheaf S n ⟶ (Gm S).obj where
  app T := AddCommGrpCat.ofHom (rootsOfUnity n Γ(T.unop.left, ⊤)).subtype.toAdditive

lemma muPresheafι_comp_powHom (n : ℕ) : muPresheafι S n ≫ (powHom S n).hom = 0 := by
  ext T u
  exact congrArg Additive.ofMul ((mem_rootsOfUnity n _).mp u.toMul.prop)

/-- Objectwise, the `n`-th roots of unity are the kernel of the `n`-th power map. -/
noncomputable def isLimitMuPresheafKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (muPresheafι S n) (muPresheafι_comp_powHom S n)) :=
  evaluationJointlyReflectsLimits _ fun T ↦
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
      KernelFork.IsLimit.ofι _ (KernelFork.map_condition _ _)
        (fun {A} g hg ↦ AddCommGrpCat.ofHom
          { toFun a := Additive.ofMul ⟨(g a).toMul,
              (mem_rootsOfUnity n _).mpr (congrArg Additive.toMul
                (ConcreteCategory.congr_hom hg a))⟩
            map_zero' := Subtype.ext (g.hom.map_zero)
            map_add' a b := Subtype.ext (g.hom.map_add a b) })
        (fun g hg ↦ rfl)
        (fun g hg m hm ↦ by
          ext a
          exact Subtype.ext (ConcreteCategory.congr_hom hm a))

/-- The sheaf `μ_n : T ↦ {t ∈ Γ(T, O_T)ˣ | tⁿ = 1}` of `n`-th roots of unity on the big
fpqc site over `S`, written additively. It is a subsheaf of `𝔾_m` (`muToGm`), the kernel of
the `n`-th power map (`isLimitMuKernelFork`). -/
@[expose]
noncomputable def mu (n : ℕ) : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u} where
  obj := muPresheaf S n
  property := ObjectProperty.prop_of_isLimit (Presheaf.IsSheaf (fpqcTopology.over S))
    (isLimitMuPresheafKernelFork S n) (by rintro (_ | _) <;> exact (Gm S).property)

lemma mu_obj (n : ℕ) (T : Over S) :
    (mu S n).obj.obj (op T) = AddCommGrpCat.of (Additive (rootsOfUnity n Γ(T.left, ⊤))) := rfl

@[simp]
lemma mu_map_apply (n : ℕ) {T T' : Over S} (f : T ⟶ T')
    (u : Additive (rootsOfUnity n Γ(T'.left, ⊤))) :
    (mu S n).obj.map f.op u =
      Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n u.toMul) := rfl

/-- The value of `μ_n` on an affine `S`-scheme `Spec R` is the group of `n`-th roots of unity
of `R`, written additively. -/
noncomputable def muObjSpecEquiv (n : ℕ) (R : CommRingCat.{u}) (h : Spec R ⟶ S) :
    (mu S n).obj.obj (op (Over.mk h)) ≃+ Additive (rootsOfUnity n R) :=
  -- By `mu_obj` (`rfl`), the value of `μ_n` on `Spec R` is
  -- `Additive (rootsOfUnity n Γ(Spec R, ⊤))`.
  (MulEquiv.toAdditive
      ((Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toMulEquiv.restrictRootsOfUnity n) :
    Additive (rootsOfUnity n Γ(Spec R, ⊤)) ≃+ Additive (rootsOfUnity n R))

@[simp]
lemma coe_muObjSpecEquiv_apply (n : ℕ) (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (ζ : Additive (rootsOfUnity n Γ(Spec R, ⊤))) :
    (((muObjSpecEquiv S n R h ζ).toMul : Rˣ) : R) =
      (Scheme.ΓSpecIso R).hom ((ζ.toMul : Γ(Spec R, ⊤)ˣ) : Γ(Spec R, ⊤)) :=
  (rfl)

@[simp]
lemma coe_muObjSpecEquiv_symm_apply (n : ℕ) (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (ζ : Additive (rootsOfUnity n R)) :
    ((Additive.toMul (α := rootsOfUnity n Γ(Spec R, ⊤)) ((muObjSpecEquiv S n R h).symm ζ) :
      Γ(Spec R, ⊤)ˣ) : Γ(Spec R, ⊤)) =
      (Scheme.ΓSpecIso R).inv ((ζ.toMul : Rˣ) : R) :=
  (rfl)

/-- The inclusion `μ_n ⟶ 𝔾_m`. -/
noncomputable def muToGm (n : ℕ) : mu S n ⟶ Gm S where
  hom := muPresheafι S n

@[simp]
lemma muToGm_app_apply (n : ℕ) (T : Over S) (u : Additive (rootsOfUnity n Γ(T.left, ⊤))) :
    (muToGm S n).hom.app (op T) u = Additive.ofMul (u.toMul : Γ(T.left, ⊤)ˣ) := (rfl)

/-- On an affine test scheme `Spec R`, the inclusion `μ_n ⟶ 𝔾_m` is the inclusion of the
`n`-th roots of unity of `R` into `Rˣ`. -/
lemma gmObjSpecEquiv_muToGm_app (n : ℕ) (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (ζ : (mu S n).obj.obj (op (Over.mk h))) :
    gmObjSpecEquiv S R h ((muToGm S n).hom.app _ ζ) =
      Additive.ofMul ((muObjSpecEquiv S n R h ζ).toMul : Rˣ) :=
  (rfl)

@[reassoc (attr := simp)]
lemma muToGm_comp_powHom (n : ℕ) : muToGm S n ≫ powHom S n = 0 := by
  ext1
  exact muPresheafι_comp_powHom S n

/-- The `l`-th power map kills `μ_k` whenever `k ∣ l`. -/
@[reassoc]
lemma muToGm_comp_powHom_of_dvd {k l : ℕ} (h : k ∣ l) : muToGm S k ≫ powHom S l = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [powHom_mul, muToGm_comp_powHom_assoc, zero_comp]

/-- `μ_n` is the kernel of the `n`-th power map `𝔾_m ⟶ 𝔾_m`. -/
noncomputable def isLimitMuKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGm S n) (muToGm_comp_powHom S n)) :=
  isLimitOfReflects (sheafToPresheaf _ _) <|
    (KernelFork.isLimitMapConeEquiv _ _).symm (isLimitMuPresheafKernelFork S n)

/-- **`μ_n` is the kernel in the Kummer sequence.** For every topology `J` on schemes coarser
than the fpqc topology, such as the étale topology, the sheaf `μ_n` on the site `Over S` for `J`
is the kernel of the `n`-th power map `𝔾_m ⟶ 𝔾_m`. -/
@[stacks 03PL]
noncomputable def isLimitMuKernelForkMap (J : GrothendieckTopology Scheme.{u})
    [(𝟭 (Over S)).IsContinuous (J.over S) (fpqcTopology.over S)] (n : ℕ) :
    IsLimit ((KernelFork.ofι (muToGm S n) (muToGm_comp_powHom S n)).map
      ((𝟭 (Over S)).sheafPushforwardContinuous AddCommGrpCat.{u} (J.over S)
        (fpqcTopology.over S))) :=
  KernelFork.mapIsLimit _ (isLimitMuKernelFork S n) _

/-- `μ_1` is the zero sheaf. -/
lemma isZero_mu_one : IsZero (mu S 1) :=
  IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _ <|
    Functor.isZero _ fun T ↦
      AddCommGrpCat.isZero_of_subsingleton (.of (Additive (rootsOfUnity 1 Γ(T.unop.left, ⊤))))

section Transition

/-! ### Maps between the sheaves of roots of unity

The kernel property of `μ_n` gives the maps `μ_k ⟶ μ_n`, `ζ ↦ ζ ^ m`, for `k ∣ m * n`, and the
inclusions `μ_n ⟶ μ_k` for `n ∣ k`. A map into `μ_n` is determined by its composite with the
inclusion `μ_n ⟶ 𝔾_m` (`mu_hom_ext`), which gives their composition laws. -/

variable {k l n p : ℕ}

/-- Two maps into `μ_n` agree when they agree after the inclusion `μ_n ⟶ 𝔾_m`. -/
lemma mu_hom_ext {F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}} {f g : F ⟶ mu S n}
    (h : f ≫ muToGm S n = g ≫ muToGm S n) : f = g :=
  Fork.IsLimit.hom_ext (isLimitMuKernelFork S n) h

/-- For `k ∣ m * n`, the map `μ_k ⟶ μ_n`, `ζ ↦ ζ ^ m`: the factorisation of `u ↦ u ^ m` on
`μ_k ⊂ 𝔾_m` through the kernel `μ_n` of the `n`-th power map. -/
noncomputable def muPow (m : ℕ) (h : k ∣ m * n) : mu S k ⟶ mu S n :=
  (isLimitMuKernelFork S n).lift (KernelFork.ofι (muToGm S k ≫ powHom S m)
    (by rw [Category.assoc, ← powHom_mul, muToGm_comp_powHom_of_dvd S h]))

/-- The map `ζ ↦ ζ ^ m` followed by the inclusion of `μ_n` is `u ↦ u ^ m` on `μ_k ⊂ 𝔾_m`. -/
@[reassoc (attr := simp)]
lemma muPow_comp_muToGm (m : ℕ) (h : k ∣ m * n) :
    muPow S m h ≫ muToGm S n = muToGm S k ≫ powHom S m :=
  Fork.IsLimit.lift_ι _

/-- For `n ∣ k`, the inclusion `μ_n ⟶ μ_k`: the factorisation of `μ_n ⊂ 𝔾_m` through the kernel
`μ_k` of the `k`-th power map. -/
noncomputable def muIncl (h : n ∣ k) : mu S n ⟶ mu S k :=
  (isLimitMuKernelFork S k).lift (KernelFork.ofι (muToGm S n) (muToGm_comp_powHom_of_dvd S h))

/-- The inclusion `μ_n ⟶ μ_k` is compatible with the inclusions into `𝔾_m`. -/
@[reassoc (attr := simp)]
lemma muIncl_comp_muToGm (h : n ∣ k) : muIncl S h ≫ muToGm S k = muToGm S n :=
  Fork.IsLimit.lift_ι _

/-- On sections over an `S`-scheme `T`, the map `μ_k ⟶ μ_n` raises a root of unity to the
`m`-th power. -/
@[simp]
lemma coe_muPow_app_apply (m : ℕ) (h : k ∣ m * n) (T : Over S)
    (ζ : Additive (rootsOfUnity k Γ(T.left, ⊤))) :
    ((Additive.toMul (α := rootsOfUnity n Γ(T.left, ⊤)) ((muPow S m h).hom.app (op T) ζ) :
      Γ(T.left, ⊤)ˣ)) = (ζ.toMul : Γ(T.left, ⊤)ˣ) ^ m :=
  -- By `muToGm_app_apply` and `powHom_app_apply` (both `rfl`), this is the factorisation
  -- `muPow_comp_muToGm` evaluated at `ζ`.
  congrArg Additive.toMul congr($(muPow_comp_muToGm S m h).hom.app (op T) ζ)

/-- On sections over an `S`-scheme `T`, the inclusion `μ_n ⟶ μ_k` regards an `n`-th root of
unity as a `k`-th root of unity. -/
@[simp]
lemma coe_muIncl_app_apply (h : n ∣ k) (T : Over S)
    (ζ : Additive (rootsOfUnity n Γ(T.left, ⊤))) :
    ((Additive.toMul (α := rootsOfUnity k Γ(T.left, ⊤)) ((muIncl S h).hom.app (op T) ζ) :
      Γ(T.left, ⊤)ˣ)) = (ζ.toMul : Γ(T.left, ⊤)ˣ) :=
  -- By `muToGm_app_apply` (`rfl`), this is the factorisation `muIncl_comp_muToGm` evaluated at
  -- `ζ`.
  congrArg Additive.toMul congr($(muIncl_comp_muToGm S h).hom.app (op T) ζ)

/-- Power maps between roots of unity compose by multiplying the exponents. -/
@[reassoc (attr := simp)]
lemma muPow_comp_muPow (m m' : ℕ) (h : k ∣ m * n) (h' : n ∣ m' * p) :
    muPow S m h ≫ muPow S m' h' =
      muPow S (m * m') (h.trans ((mul_dvd_mul_left m h').trans (mul_assoc m m' p).symm.dvd)) :=
  mu_hom_ext S (by simp [powHom_mul])

/-- Inclusions of roots of unity compose to the inclusion. -/
@[reassoc (attr := simp)]
lemma muIncl_comp_muIncl (h : n ∣ k) (h' : k ∣ l) :
    muIncl S h ≫ muIncl S h' = muIncl S (h.trans h') :=
  mu_hom_ext S (by simp)

/-- The inclusion of `μ_n` into itself is the identity. -/
@[simp]
lemma muIncl_self (h : n ∣ n) : muIncl S h = 𝟙 (mu S n) :=
  mu_hom_ext S (by simp)

/-- The map `ζ ↦ ζ ^ 1` from `μ_k` to `μ_n` is the inclusion. -/
@[simp]
lemma muPow_one (h : k ∣ 1 * n) : muPow S 1 h = muIncl S (h.trans (one_mul n).dvd) :=
  mu_hom_ext S (by simp)

/-- The inclusion `μ_n ⟶ μ_k` followed by `ζ ↦ ζ ^ m` is `ζ ↦ ζ ^ m` on `μ_n`. -/
@[reassoc (attr := simp)]
lemma muIncl_comp_muPow (m : ℕ) (h : n ∣ k) (h' : k ∣ m * p) :
    muIncl S h ≫ muPow S m h' = muPow S m (h.trans h') :=
  mu_hom_ext S (by simp)

/-- The map `ζ ↦ ζ ^ m` followed by the inclusion `μ_n ⟶ μ_l` is `ζ ↦ ζ ^ m` into `μ_l`. -/
@[reassoc (attr := simp)]
lemma muPow_comp_muIncl (m : ℕ) (h : k ∣ m * n) (h' : n ∣ l) :
    muPow S m h ≫ muIncl S h' = muPow S m (h.trans (mul_dvd_mul_left m h')) :=
  mu_hom_ext S (by simp)

/-- On `μ_n`, the map `ζ ↦ ζ ^ m` is multiplication by `m` in additive notation. In particular,
for `k = m * n`, the inclusion `μ_n ⟶ μ_k` followed by `ζ ↦ ζ ^ m` is multiplication by `m`. -/
lemma muPow_eq_nsmul_id (m : ℕ) (h : n ∣ m * n) : muPow S m h = m • 𝟙 (mu S n) :=
  mu_hom_ext S (by
    rw [muPow_comp_muToGm, powHom_eq_nsmul_id, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
      Category.comp_id, Category.id_comp])

end Transition

section OverMapPullback

/-! ### Restriction along a morphism of base schemes

For a morphism `f : T ⟶ S`, the functor `Over.map f : Over T ⥤ Over S` regards a `T`-scheme as an
`S`-scheme, and pulling back sheaves along it restricts sheaves on the big site of `S` to the big
site of `T` (`CategoryTheory.GrothendieckTopology.overMapPullback`). The sheaves `𝔾_m` and `μ_n`
of `S` restrict to those of `T`, compatibly with the inclusion `μ_n ⟶ 𝔾_m` and the `n`-th power
map. -/

variable {S} {T : Scheme.{u}} (f : T ⟶ S)

/-- The restriction of `𝔾_m` of `S` to the big site of `T`, along `f : T ⟶ S`, is `𝔾_m` of `T`:
both send a `T`-scheme `X` to `Γ(X, O_X)ˣ`. -/
noncomputable def GmOverMapPullbackIso :
    (fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj (Gm S) ≅ Gm T :=
  -- Both sheaves have the same sections and restriction maps, by definition.
  Iso.refl _

@[simp]
lemma GmOverMapPullbackIso_hom_hom_app_apply (X : (Over T)ᵒᵖ)
    (a : ((fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj (Gm S)).obj.obj X) :
    (GmOverMapPullbackIso f).hom.hom.app X a = a :=
  (rfl)

@[simp]
lemma GmOverMapPullbackIso_inv_hom_app_apply (X : (Over T)ᵒᵖ) (a : (Gm T).obj.obj X) :
    (GmOverMapPullbackIso f).inv.hom.app X a = a :=
  (rfl)

/-- The restriction of `μ_n` of `S` to the big site of `T`, along `f : T ⟶ S`, is `μ_n` of `T`:
both send a `T`-scheme `X` to the `n`-th roots of unity of `Γ(X, O_X)`. -/
noncomputable def muOverMapPullbackIso (n : ℕ) :
    (fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj (mu S n) ≅ mu T n :=
  -- Both sheaves have the same sections and restriction maps, by definition.
  Iso.refl _

@[simp]
lemma muOverMapPullbackIso_hom_hom_app_apply (n : ℕ) (X : (Over T)ᵒᵖ)
    (a : ((fpqcTopology.overMapPullback AddCommGrpCat.{u} f).obj (mu S n)).obj.obj X) :
    (muOverMapPullbackIso f n).hom.hom.app X a = a :=
  (rfl)

@[simp]
lemma muOverMapPullbackIso_inv_hom_app_apply (n : ℕ) (X : (Over T)ᵒᵖ) (a : (mu T n).obj.obj X) :
    (muOverMapPullbackIso f n).inv.hom.app X a = a :=
  (rfl)

/-- The restriction of the `n`-th power map of `𝔾_m` of `S` along `f : T ⟶ S` is the `n`-th power
map of `𝔾_m` of `T`. -/
@[reassoc]
lemma GmOverMapPullbackIso_hom_comp_powHom (n : ℕ) :
    (GmOverMapPullbackIso f).hom ≫ powHom T n =
      (fpqcTopology.overMapPullback AddCommGrpCat.{u} f).map (powHom S n) ≫
        (GmOverMapPullbackIso f).hom := by
  simp only [powHom_eq_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

/-- The restriction of the inclusion `μ_n ⟶ 𝔾_m` of `S` along `f : T ⟶ S` is the inclusion
`μ_n ⟶ 𝔾_m` of `T`. -/
@[reassoc]
lemma muOverMapPullbackIso_hom_comp_muToGm (n : ℕ) :
    (muOverMapPullbackIso f n).hom ≫ muToGm T n =
      (fpqcTopology.overMapPullback AddCommGrpCat.{u} f).map (muToGm S n) ≫
        (GmOverMapPullbackIso f).hom := by
  ext ⟨X⟩ a
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, GmOverMapPullbackIso_hom_hom_app_apply,
    muOverMapPullbackIso_hom_hom_app_apply]
  exact (muToGm_app_apply T n X a).trans (muToGm_app_apply S n ((Over.map f).obj X) a).symm

end OverMapPullback

end AlgebraicGeometry.Scheme
