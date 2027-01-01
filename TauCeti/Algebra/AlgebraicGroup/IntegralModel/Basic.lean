/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Flat
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Coalgebra.Cocommutative

/-!
# Smooth affine integral models

Let `O` be a commutative ring with an algebra map to a commutative ring `K`, typically a valuation
ring and its fraction field, and let `G` be an affine group of finite type over `K` with coordinate
Hopf algebra `H`. A smooth affine `O`-model of `G` is a smooth commutative Hopf `O`-algebra `A`,
of finite type, together with a Hopf isomorphism `K ⊗[O] A ≅ H`. We call the base change
`K ⊗[O] A` the generic fiber of the model; this is shorthand, as `K` is an arbitrary `O`-algebra
and need not be the fraction field of a domain `O`. The integral points of the model are the image
of `𝒢(O) = Hom_O(A, O)` in `G(K) = Hom_K(H, K)` under base change along `O → K`. When `O → K` is
injective (`FaithfulSMul O K`), a point `g` of `G` is integral exactly when `g` takes values in
the image of `O` on the image of `A`. Morphisms of models are Hopf maps of the coordinate algebras
over the identity of `H`, that is, morphisms of the corresponding objects of
`CostructuredArrow (FiniteTypeCommHopfAlgCat.baseChangeFunctor) H`; they compare integral points,
and when `O → K` is injective there is at most one morphism between two models.

Over a local ring `O` with residue field `κ`, the special fiber of `𝒢` is the base change
`κ ⊗[O] A`. When `K` is a field, a model has connected fibers when its two selected base changes,
to `K` and to `κ`, are geometrically connected; other fibers of `Spec A → Spec O` are not tested.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel`: a smooth affine `O`-model of an affine `K`-group.
* `TauCeti.IntegralModel.SmoothModel.isCocomm_coord`: smooth models of commutative groups are
  commutative when `O → K` is injective.
* `TauCeti.IntegralModel.SmoothModel.integralPoints`: the subgroup of `G(K)` of integral points,
  with membership criterion `SmoothModel.mem_integralPoints_iff`.
* `TauCeti.IntegralModel.SmoothModel.integralPoints_eq_map`: the integral points are the image of
  those of the coordinate algebra, under the identification of the points of `G` and of the generic
  fiber (`SmoothModel.mapDomain_genericFiberIso_inv_hom`,
  `SmoothModel.mapDomain_genericFiberIso_hom_inv`).
* `TauCeti.IntegralModel.SmoothModel.exists_forall_smul_apply_mem_range`: when `K` is the total
  ring of fractions of `O`, functions on `G` have bounded denominators on the integral points.
* `TauCeti.IntegralModel.SmoothModel.Hom`: morphisms of models, at most one between two models
  when `O → K` is injective (`SmoothModel.Hom.instSubsingleton`);
  `SmoothModel.Hom.integralPoints_le` compares integral points along a morphism, and
  `SmoothModel.integralPointsHom` is the homomorphism `𝒢(O) → G(K)` with this range.
* `TauCeti.IntegralModel.SmoothModel.ofIso`: transport of a model along an isomorphism of generic
  fibers, with integral points `SmoothModel.integralPoints_ofIso` and points with values in a
  subring `SmoothModel.pointsIn_ofIso`.
* `TauCeti.IntegralModel.SmoothModel.ext_of_genericFiberIso_eq`,
  `SmoothModel.integralPoints_eq_of_genericFiberIso_eq` and
  `SmoothModel.mem_pointsIn_iff_of_genericFiberIso_eq`: equality of models, and the points of a
  model, when its coordinate algebra is known up to an equality.
* `TauCeti.IntegralModel.SmoothModel.pointsIn`: the points of a model with values in a subring `B`
  of a `K`-algebra `L`, as a subgroup of `G(L)`; `SmoothModel.integralPoints_eq_pointsIn_bot` is
  the case of the image of `O` in `K`.
* `TauCeti.IntegralModel.SmoothModel.specialFiber` and `SmoothModel.HasConnectedFibers`: the
  special fiber and the connectedness condition on the two selected base changes.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.2.2–1.2.5, pp. 17–18.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.IntegralModel

universe u

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K]

/-- A smooth affine `O`-model of the affine `K`-group with coordinate Hopf algebra `H`: a smooth
commutative Hopf `O`-algebra of finite type with a Hopf isomorphism from its generic fiber
`K ⊗[O] O[𝒢]` to `H` ([Bruhat–Tits II], 1.2.2–1.2.5). -/
structure SmoothModel (O K : Type u) [CommRing O] [CommRing K] [Algebra O K]
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) where
  /-- The coordinate Hopf algebra `O[𝒢]` of the model. -/
  coord : FiniteTypeCommHopfAlgCat.{u, u} O
  /-- The coordinate algebra of the model is smooth over `O`. -/
  smooth : Algebra.Smooth O coord
  /-- The identification `K ⊗[O] O[𝒢] ≅ H` of the generic fiber. -/
  genericFiberIso : FiniteTypeCommHopfAlgCat.baseChange (K := K) coord ≅ H

namespace SmoothModel

attribute [instance] SmoothModel.smooth

variable {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

/-- A smooth model of a commutative group is commutative, when `O → K` is injective. -/
theorem isCocomm_coord [FaithfulSMul O K] [hH : _root_.Coalgebra.IsCocomm K H] :
    _root_.Coalgebra.IsCocomm O 𝒢.coord := by
  let i := CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)
  have : _root_.Coalgebra.IsCocomm K (K ⊗[O] 𝒢.coord) :=
    Coalgebra.IsCocomm.of_surjective (hA := hH) i.symm i.symm.surjective
  exact Coalgebra.IsCocomm.of_baseChange_of_flat (K := K)

/-- The integral points of a smooth model, as a subgroup of the points `G(K) = Hom_K(H, K)` of its
generic fiber: the points whose pullback along the generic fiber isomorphism is an integral point
of the coordinate algebra. -/
noncomputable def integralPoints : Subgroup (WithConv (H →ₐ[K] K)) :=
  (IntegralModel.integralPoints O K 𝒢.coord).comap
    (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) :
      WithConv (H →ₐ[K] K) →* WithConv (K ⊗[O] 𝒢.coord →ₐ[K] K))

/-- Unfolding lemma for `SmoothModel.integralPoints`. -/
theorem integralPoints_def :
    𝒢.integralPoints = (IntegralModel.integralPoints O K 𝒢.coord).comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) :
        WithConv (H →ₐ[K] K) →* WithConv (K ⊗[O] 𝒢.coord →ₐ[K] K)) :=
  (rfl)

/-- A point `g` of `G` lies in the integral points of `𝒢` exactly when its pullback along the
generic fiber isomorphism is an integral point of the coordinate algebra. -/
theorem mem_integralPoints_iff_mapDomain (g : WithConv (H →ₐ[K] K)) :
    g ∈ 𝒢.integralPoints ↔
      BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g ∈
        IntegralModel.integralPoints O K 𝒢.coord := by
  rw [integralPoints_def, Subgroup.mem_comap]

/-- When `O → K` is injective, a point `g` of `G` is integral for `𝒢` exactly when it takes
values in the image of `O` on the image of every `a ∈ O[𝒢]` in `H`. -/
theorem mem_integralPoints_iff [FaithfulSMul O K] (g : WithConv (H →ₐ[K] K)) :
    g ∈ 𝒢.integralPoints ↔ ∀ a : 𝒢.coord,
      g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) ∈
        (algebraMap O K).range := by
  simp only [mem_integralPoints_iff_mapDomain, IntegralModel.mem_integralPoints_iff,
    BialgHom.mapDomain_apply_apply, RingHom.mem_rangeS, RingHom.mem_range]

open scoped nonZeroDivisors in
/-- When `K` is the total ring of fractions of `O`, every function `h` on `G` has bounded
denominators on the integral points of `𝒢`. -/
theorem exists_forall_smul_apply_mem_range [IsFractionRing O K] (h : H) :
    ∃ d ∈ O⁰, ∀ g ∈ 𝒢.integralPoints, d • g h ∈ (algebraMap O K).range := by
  obtain ⟨⟨a, d, hd⟩, hda⟩ := IsLocalizedModule.surj O⁰ (TensorProduct.mk O K 𝒢.coord 1)
    (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv h)
  refine ⟨d, hd, fun g hg ↦ ?_⟩
  obtain ⟨y, hy⟩ := (𝒢.mem_integralPoints_iff g).1 hg a
  refine ⟨y, hy.trans ?_⟩
  have hda' : algebraMap O K d • FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv h =
      1 ⊗ₜ[O] a := by
    simpa only [Submonoid.mk_smul, TensorProduct.mk_apply, algebraMap_smul] using hda
  rw [← hda', map_smul, map_smul, FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply,
    algebraMap_smul]

/-- The homomorphism `𝒢(O) → G(K)`: base change of a point to `K`, followed by the identification
of the generic fiber of `𝒢` with `G`. Its range is `𝒢.integralPoints`. -/
noncomputable def integralPointsHom : WithConv (𝒢.coord →ₐ[O] O) →* WithConv (H →ₐ[K] K) :=
  (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) :
    WithConv (K ⊗[O] 𝒢.coord →ₐ[K] K) →* WithConv (H →ₐ[K] K)).comp
      (AlgHom.pointsBaseChange (k := O) (A := 𝒢.coord) K)

/-- The point of `G(K)` given by `x ∈ 𝒢(O)` takes the value `x a` on the image of `a ∈ O[𝒢]`. -/
@[simp]
theorem integralPointsHom_apply (x : WithConv (𝒢.coord →ₐ[O] O)) (a : 𝒢.coord) :
    𝒢.integralPointsHom x (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) =
      algebraMap O K (x a) := by
  rw [integralPointsHom, MonoidHom.comp_apply, BialgHom.mapDomain_apply_apply,
    FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply, AlgHom.pointsBaseChange_apply_tmul, one_mul]

/-- The identification of the points of the generic fiber of `𝒢` with the points of `G` is a left
inverse of the identification in the other direction. -/
@[simp]
theorem mapDomain_genericFiberIso_inv_hom {A : Type*} [CommSemiring A] [Algebra K A]
    (g : WithConv (H →ₐ[K] A)) :
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom) g) = g := by
  ext a
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  exact congrArg g.ofConv (FiniteTypeCommHopfAlgCat.toBialgHom_hom_inv_apply 𝒢.genericFiberIso a)

/-- The identification of the points of `G` with the points of the generic fiber of `𝒢` is a left
inverse of the identification in the other direction. -/
@[simp]
theorem mapDomain_genericFiberIso_hom_inv {A : Type*} [CommSemiring A] [Algebra K A]
    (g : WithConv (K ⊗[O] 𝒢.coord →ₐ[K] A)) :
    BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom)
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv) g) = g := by
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
  exact congrArg g.ofConv (FiniteTypeCommHopfAlgCat.toBialgHom_inv_hom_apply 𝒢.genericFiberIso a)

/-- The integral points of `𝒢` are the image of the integral points of the coordinate algebra under
the identification of the generic fiber of `𝒢` with `G`. -/
theorem integralPoints_eq_map :
    𝒢.integralPoints = (IntegralModel.integralPoints O K 𝒢.coord).map
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.inv)) := by
  rw [Subgroup.map_eq_comap_of_inverse 𝒢.mapDomain_genericFiberIso_hom_inv
    𝒢.mapDomain_genericFiberIso_inv_hom, integralPoints_def]

/-- The range of `𝒢(O) → G(K)` is the subgroup of integral points. -/
theorem range_integralPointsHom : 𝒢.integralPointsHom.range = 𝒢.integralPoints := by
  rw [integralPointsHom, ← MonoidHom.map_range, ← IntegralModel.integralPoints_def,
    integralPoints_eq_map]

/-- Two smooth models are equal when their coordinate algebras are, compatibly with the
identifications of the generic fibers. -/
theorem ext_of_genericFiberIso_eq {𝒢 𝒢' : SmoothModel O K H} (h : 𝒢.coord = 𝒢'.coord)
    (he : 𝒢.genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K)) h) ≪≫ 𝒢'.genericFiberIso) :
    𝒢 = 𝒢' := by
  obtain ⟨A, _, e⟩ := 𝒢
  obtain ⟨A', _, e'⟩ := 𝒢'
  obtain rfl : A = A' := h
  simpa using he

/-- The integral points of a smooth model whose coordinate algebra is known to be `A` and whose
generic fiber is identified with `Spec H` through `e : K ⊗[O] A ≅ H`: the points whose pullback
along `e` is an integral point of `A`. -/
theorem integralPoints_eq_of_genericFiberIso_eq {A : FiniteTypeCommHopfAlgCat.{u, u} O}
    {e : FiniteTypeCommHopfAlgCat.baseChange (K := K) A ≅ H} (h : 𝒢.coord = A)
    (he : 𝒢.genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K)) h) ≪≫ e) :
    𝒢.integralPoints = (IntegralModel.integralPoints O K A).comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) :
        WithConv (H →ₐ[K] K) →* WithConv (K ⊗[O] A →ₐ[K] K)) := by
  subst h
  rw [integralPoints_def, he, eqToIso_refl, Iso.refl_trans]

/-- Transport of a smooth model along an isomorphism `e : H ≅ H'` of the coordinate Hopf algebras of
its generic fiber: the same group scheme over `O`, with its generic fiber identified with
`Spec H'` through `e`. -/
noncomputable def ofIso {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    SmoothModel O K H' where
  coord := 𝒢.coord
  smooth := 𝒢.smooth
  genericFiberIso := 𝒢.genericFiberIso ≪≫ e

/-- Transport does not change the coordinate algebra. -/
@[simp]
theorem ofIso_coord {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    (𝒢.ofIso e).coord = 𝒢.coord :=
  (rfl)

/-- The generic fiber isomorphism of a model transported along `e` is that of the original model
followed by `e`, transported along `ofIso_coord`. -/
@[simp]
theorem ofIso_genericFiberIso {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    (𝒢.ofIso e).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K)) (𝒢.ofIso_coord e)) ≪≫
        𝒢.genericFiberIso ≪≫ e := by
  -- `ofIso_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

/-- Transport along the identity does not change a smooth model. -/
@[simp]
theorem ofIso_refl : 𝒢.ofIso (Iso.refl H) = 𝒢 :=
  ext_of_genericFiberIso_eq (𝒢.ofIso_coord _) (by simp)

/-- Transport along `e` and then along `e'` is transport along the composite. -/
@[simp]
theorem ofIso_ofIso {H' H'' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') (e' : H' ≅ H'') :
    (𝒢.ofIso e).ofIso e' = 𝒢.ofIso (e ≪≫ e') :=
  ext_of_genericFiberIso_eq (by rw [ofIso_coord, ofIso_coord, ofIso_coord]) (by ext1; simp)

/-- The integral points of a model transported along `e : H ≅ H'` are the points whose pullback
along `e` is an integral point of the original model. -/
@[simp]
theorem integralPoints_ofIso {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    (𝒢.ofIso e).integralPoints = 𝒢.integralPoints.comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) :
        WithConv (H' →ₐ[K] K) →* WithConv (H →ₐ[K] K)) := by
  rw [integralPoints_eq_of_genericFiberIso_eq _ (𝒢.ofIso_coord e) (𝒢.ofIso_genericFiberIso e),
    integralPoints_def, Subgroup.comap_comap, ← BialgHom.mapDomain_comp,
    ← FiniteTypeCommHopfAlgCat.toBialgHom_comp, Iso.trans_hom]

section PointsIn

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
  (B : Subalgebra O L)

/-- The points `𝒢(B)` of a smooth model with values in an `O`-subalgebra `B` of a commutative
`K`-algebra `L`, as a subgroup of the points `G(L) = Hom_K(H, L)` of its generic fiber: the image of
`Hom_O(O[𝒢], B)` under `IntegralModel.pointsMap`. For `L` the fraction field of a strict
henselization `B` of `O`, this is the subgroup `𝒢(O^sh) ≤ G(K^sh)`. -/
noncomputable def pointsIn : Subgroup (WithConv (H →ₐ[K] L)) :=
  (pointsMap (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)) B).range

/-- Unfolding lemma for `SmoothModel.pointsIn`. -/
theorem pointsIn_def :
    𝒢.pointsIn B = (pointsMap (_root_.CommHopfAlgCat.ofIso
      ((ObjectProperty.ι _).mapIso 𝒢.genericFiberIso)) B).range :=
  (rfl)

/-- A point `g` of `G(L)` lies in `𝒢(B)` exactly when it takes values in `B` on the image in `H` of
a generating family of `O[𝒢]`. -/
theorem mem_pointsIn_iff_of_adjoin_eq_top {s : Set 𝒢.coord} (hs : Algebra.adjoin O s = ⊤)
    {g : WithConv (H →ₐ[K] L)} :
    g ∈ 𝒢.pointsIn B ↔ ∀ a ∈ s,
      g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) ∈ B := by
  rw [pointsIn_def, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_pointsMap_iff_of_adjoin_eq_top _ _ hs,
    ← FiniteTypeCommHopfAlgCat.toBialgHom_ofIso_ι_mapIso, BialgEquiv.coe_toBialgHom]

/-- `mem_pointsIn_iff_of_adjoin_eq_top` for a smooth model whose coordinate algebra is known to be
`A` and whose generic fiber is identified with `Spec H` through `e : K ⊗[O] A ≅ H`. -/
theorem mem_pointsIn_iff_of_genericFiberIso_eq {A : FiniteTypeCommHopfAlgCat.{u, u} O}
    {e : FiniteTypeCommHopfAlgCat.baseChange (K := K) A ≅ H} (h : 𝒢.coord = A)
    (he : 𝒢.genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K)) h) ≪≫ e)
    {s : Set A} (hs : Algebra.adjoin O s = ⊤) {g : WithConv (H →ₐ[K] L)} :
    g ∈ 𝒢.pointsIn B ↔
      ∀ a ∈ s, g (FiniteTypeCommHopfAlgCat.toBialgHom e.hom (1 ⊗ₜ[O] a)) ∈ B := by
  subst h
  rw [mem_pointsIn_iff_of_adjoin_eq_top _ _ hs, he, eqToIso_refl, Iso.refl_trans]

/-- A point `g` of `G(L)` lies in `𝒢(B)` exactly when it takes values in `B` on the image of every
`a ∈ O[𝒢]` in `H`. -/
theorem mem_pointsIn_iff {g : WithConv (H →ₐ[K] L)} :
    g ∈ 𝒢.pointsIn B ↔ ∀ a : 𝒢.coord,
      g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a)) ∈ B := by
  simpa using 𝒢.mem_pointsIn_iff_of_adjoin_eq_top B (Algebra.adjoin_univ O 𝒢.coord)

/-- When `O → K` is injective, the integral points of a smooth model are its points with values in
the image of `O` in `K`. -/
theorem integralPoints_eq_pointsIn_bot [FaithfulSMul O K] :
    𝒢.integralPoints = 𝒢.pointsIn (⊥ : Subalgebra O K) := by
  ext g
  simp only [mem_integralPoints_iff, mem_pointsIn_iff, Algebra.mem_bot, RingHom.mem_range,
    Set.mem_range]

/-- The points with values in `B` of a model transported along `e : H ≅ H'` are the points whose
pullback along `e` is a point of the original model with values in `B`. -/
@[simp]
theorem pointsIn_ofIso {H' : FiniteTypeCommHopfAlgCat.{u, u} K} (e : H ≅ H') :
    (𝒢.ofIso e).pointsIn B = (𝒢.pointsIn B).comap
      (BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) :
        WithConv (H' →ₐ[K] L) →* WithConv (H →ₐ[K] L)) := by
  ext g
  simp [mem_pointsIn_iff_of_genericFiberIso_eq _ _ (𝒢.ofIso_coord e)
    (𝒢.ofIso_genericFiberIso e) (Algebra.adjoin_univ O 𝒢.coord), mem_pointsIn_iff]

end PointsIn

/-- A smooth model as an object of `CostructuredArrow FiniteTypeCommHopfAlgCat.baseChangeFunctor H`:
its coordinate algebra together with its generic fiber isomorphism. -/
noncomputable abbrev toCostructuredArrow :
    CostructuredArrow (FiniteTypeCommHopfAlgCat.baseChangeFunctor (k := O) (K := K)) H :=
  CostructuredArrow.mk 𝒢.genericFiberIso.hom

/-- A morphism of smooth models `𝒢' → 𝒢`, given by a Hopf map `O[𝒢] → O[𝒢']` of coordinate
algebras over the identity of `H`: a morphism `𝒢.toCostructuredArrow ⟶ 𝒢'.toCostructuredArrow`,
with identity `𝟙`, composition `≫`, underlying Hopf map `CostructuredArrow.Hom.left` and
compatibility `CostructuredArrow.w`. -/
abbrev Hom (𝒢 𝒢' : SmoothModel O K H) : Type u :=
  𝒢.toCostructuredArrow ⟶ 𝒢'.toCostructuredArrow

namespace Hom

variable {𝒢} {𝒢' : SmoothModel O K H}

/-- A morphism of models intertwines the generic fiber isomorphisms, as bialgebra maps. -/
theorem toBialgHom_genericFiberIso_hom_comp (f : Hom 𝒢 𝒢') :
    (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.hom).comp
        (_root_.Bialgebra.TensorProduct.map (_root_.BialgHom.id K K)
          (FiniteTypeCommHopfAlgCat.toBialgHom f.left)) =
      FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom := by
  simpa only [CostructuredArrow.mk_left, CostructuredArrow.mk_hom_eq_self,
    FiniteTypeCommHopfAlgCat.toBialgHom_comp, FiniteTypeCommHopfAlgCat.baseChangeFunctor_map,
    FiniteTypeCommHopfAlgCat.toBialgHom_baseChangeMap] using
    congrArg FiniteTypeCommHopfAlgCat.toBialgHom (CostructuredArrow.w f)

/-- On pure tensors `1 ⊗ a`, a morphism of models is compatible with the generic-fiber
isomorphisms. -/
@[simp]
lemma genericFiberIso_hom_one_tmul (f : Hom 𝒢 𝒢') (a : 𝒢.coord) :
    FiniteTypeCommHopfAlgCat.toBialgHom 𝒢'.genericFiberIso.hom
        (1 ⊗ₜ[O] FiniteTypeCommHopfAlgCat.toBialgHom (H := 𝒢.coord) (K := 𝒢'.coord) f.left a) =
      FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a) := by
  simpa only [CostructuredArrow.mk_left, BialgHom.comp_apply, Bialgebra.TensorProduct.map_tmul,
    BialgHom.id_apply] using DFunLike.congr_fun (toBialgHom_genericFiberIso_hom_comp f) (1 ⊗ₜ[O] a)

/-- When `O → K` is injective, there is at most one morphism between two smooth models. -/
instance instSubsingleton [FaithfulSMul O K] : Subsingleton (Hom 𝒢 𝒢') :=
  ⟨fun f f' ↦ CostructuredArrow.hom_ext _ _ <| ObjectProperty.hom_ext _ <|
    CommHopfAlgCat.baseChangeMap_injective_hom (H := 𝒢.coord.obj) (L := 𝒢'.coord.obj)
      (FaithfulSMul.algebraMap_injective O K) <|
      congrArg (fun φ ↦ φ.hom) ((cancel_mono 𝒢'.genericFiberIso.hom).1
        ((CostructuredArrow.w f).trans (CostructuredArrow.w f').symm))⟩

/-- A morphism of models `𝒢' → 𝒢` gives an inclusion of the integral points of `𝒢'` in those
of `𝒢`. -/
theorem integralPoints_le (f : Hom 𝒢 𝒢') :
    𝒢'.integralPoints ≤ 𝒢.integralPoints := by
  intro g hg
  rw [mem_integralPoints_iff_mapDomain] at hg ⊢
  have := integralPoints_le_comap (K := K) (FiniteTypeCommHopfAlgCat.toBialgHom f.left) hg
  rwa [Subgroup.mem_comap, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    toBialgHom_genericFiberIso_hom_comp] at this

/-- A morphism of models `𝒢' → 𝒢` gives an inclusion `𝒢'(B) ≤ 𝒢(B)` of points with values in every
`O`-subalgebra `B` of a commutative `K`-algebra. -/
theorem pointsIn_le {L : Type*} [CommRing L] [Algebra K L] [Algebra O L] [IsScalarTower O K L]
    (f : Hom 𝒢 𝒢') (B : Subalgebra O L) : 𝒢'.pointsIn B ≤ 𝒢.pointsIn B := by
  intro g hg
  rw [mem_pointsIn_iff] at hg ⊢
  intro a
  rw [← f.genericFiberIso_hom_one_tmul a]
  exact hg _

end Hom

/-- The special fiber `κ ⊗[O] O[𝒢]` of a smooth model over a local ring `O` with residue
field `κ`. -/
noncomputable abbrev specialFiber [IsLocalRing O] :
    FiniteTypeCommHopfAlgCat.{u, u} (IsLocalRing.ResidueField O) :=
  FiniteTypeCommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField O) 𝒢.coord

section Fibers

variable {K : Type u} [Field K] [Algebra O K] [IsLocalRing O]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

/-- A smooth model has connected fibers when its two selected base changes, the generic fiber `G`
over `K` and the special fiber over the residue field of `O`, are geometrically connected. -/
def HasConnectedFibers : Prop :=
  geometricallyConnectedCommHopfAlgProperty K H.obj ∧
    geometricallyConnectedCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber.obj

/-- Unfolding lemma for `SmoothModel.HasConnectedFibers`. -/
theorem hasConnectedFibers_iff :
    𝒢.HasConnectedFibers ↔ geometricallyConnectedCommHopfAlgProperty K H.obj ∧
      geometricallyConnectedCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber.obj :=
  Iff.rfl

variable {𝒢}

/-- The generic fiber of a model with connected fibers is geometrically connected. -/
theorem HasConnectedFibers.genericFiber (h𝒢 : 𝒢.HasConnectedFibers) :
    geometricallyConnectedCommHopfAlgProperty K H.obj :=
  h𝒢.1

/-- The special fiber of a model with connected fibers is geometrically connected. -/
theorem HasConnectedFibers.specialFiber (h𝒢 : 𝒢.HasConnectedFibers) :
    geometricallyConnectedCommHopfAlgProperty (IsLocalRing.ResidueField O) 𝒢.specialFiber.obj :=
  h𝒢.2

end Fibers

end SmoothModel

end TauCeti.IntegralModel
