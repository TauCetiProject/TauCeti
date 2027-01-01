/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SpreadingOut
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.AdicCompletion
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FlatModel
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.GenericFiber

/-!
# Integral models away from a set of places

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a
number field, let `S` be a set of height one primes of `R`, and let `G = Spec H` be an affine group
over `K`, given by a commutative Hopf algebra `H`. An integral model of `G` away from `S` is a
finitely presented commutative Hopf algebra `𝓗` over the `S`-integers `𝒪_{K,S} = S.integer K`
together with an isomorphism of bialgebras `K ⊗[𝒪_{K,S}] 𝓗 ≃ H` identifying its generic fibre
with `H`. Over a number field, with the infinite places understood to lie in `S`, this is the
integral model through which the finite adelic points of `G` become a restricted product of the
local points `G(K_v)` with respect to the integral points `𝓗(𝒪_v)`.

For a finite place `v ∉ S`, every `S`-integer is integral at `v`, so the valuation ring `𝒪_v` of
the completion `K_v` is an algebra over `𝒪_{K,S}`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra`). The integral points
`𝓗(𝒪_v) = Hom_{𝒪_{K,S}}(𝓗, 𝒪_v)` map injectively to the local points `G(K_v)`, and their image is
the subgroup `IntegralModel.SIntegerModel.localPoints` of points of `G(K_v)` with values in `𝒪_v`
on the image of `𝓗`. The restricting subgroups of the restricted product are the subgroups
`IntegralModel.SIntegerModel.level`: `𝓗(𝒪_v)` for `v ∉ S` and all of `G(K_v)` for `v ∈ S`.

The integral points depend on the identification of the generic fibre, not only on the abstract
Hopf algebra `𝓗`: for the additive group `H = K[T]`, the model `𝒪_{K,S}[X]` identified with `H`
by `X ↦ cT`, for a nonzero `c ∈ K`, has integral points `{a ∈ K_v | c a ∈ 𝒪_v}`. This is larger
than `𝒪_v` when `c ∈ 𝒪_v` is not a unit, and smaller when `c ∉ 𝒪_v`.

Every finitely generated `H` has an integral model away from every set of places containing a
suitable finite set (`IntegralModel.SIntegerModel.exists_finset_nonempty`), by spreading out
(`TauCeti.CommHopfAlgCat.exists_finset_bialgEquiv_baseChange`). In fact no enlargement of `S` is
needed: `H` has an integral model away from every set `S` of places, including `S = ∅`
(`IntegralModel.SIntegerModel.nonempty`), by taking the schematic closure of a closed embedding
into a general linear group (`TauCeti.CommHopfAlgCat.exists_flat_bialgEquiv_baseChange`).

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel`: an integral model of `Spec H` away from `S`.
* `TauCeti.IntegralModel.SIntegerModel.localPoints`: the integral points `𝓗(𝒪_v) ⊆ G(K_v)` at a
  place `v ∉ S`, with membership criteria `SIntegerModel.mem_localPoints_iff` and
  `SIntegerModel.mem_localPoints_iff_of_adjoin_eq_top`, and the isomorphism
  `SIntegerModel.localPointsMulEquiv` with `Hom_{𝒪_{K,S}}(𝓗, 𝒪_v)`.
  A compatible map of models over a homomorphism of generic fibres carries integral points to
  integral points (`SIntegerModel.localPoints_le_comap`), and onto them when it is surjective on
  points with values in `𝒪_v` (`SIntegerModel.map_localPoints_eq_of_surjective`).
* `TauCeti.IntegralModel.SIntegerModel.level`: the restricting subgroup at a finite place.
* `TauCeti.IntegralModel.SIntegerModel.enlarge`: the base change of a model to a set `S'` of
  places, keeping the integral points at the places outside `S` and `S'`
  (`SIntegerModel.localPoints_enlarge`, `SIntegerModel.level_enlarge`) and compatible with maps of
  models (`SIntegerModel.enlarge_genericFiberEquiv_one_tmul_baseChangeMap`).
* `TauCeti.IntegralModel.SIntegerModel.finiteTypeCoord`: the coordinate algebra of a model, as a
  Hopf algebra of finite type, with its generic fibre `SIntegerModel.finiteTypeGenericFiberIso`.
* `TauCeti.IntegralModel.SIntegerModel.toSmoothModel`: a model with smooth coordinate algebra, as a
  smooth model over the `S`-integers with the same points (`SIntegerModel.pointsIn_toSmoothModel`),
  in particular over `𝒪_v` (`SIntegerModel.pointsIn_toSmoothModel_eq_localPoints`).
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_nonempty`,
  `TauCeti.IntegralModel.SIntegerModel.nonempty`: existence of integral models.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4 and Remark 3.5, pp. 5–6.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel

universe u

/-- An integral model of the affine group `G = Spec H` over the fraction field `K` of a Dedekind
domain `R`, away from a set `S` of height one primes of `R`: a finitely presented commutative Hopf
algebra over the `S`-integers `S.integer K` with an isomorphism of bialgebras from its generic
fibre to `H` (Conrad, Theorem 3.4 and Remark 3.5). The identification of the generic fibre is part
of the data: it determines the integral points `SIntegerModel.localPoints`. -/
structure SIntegerModel (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (H : Type u) [CommRing H] [HopfAlgebra K H]
    (S : Set (HeightOneSpectrum R)) where
  /-- The coordinate Hopf algebra `𝓗` of the model over the `S`-integers. -/
  coord : CommHopfAlgCat.{u} (S.integer K)
  /-- The coordinate algebra of the model is finitely presented over the `S`-integers. -/
  finitePresentation : Algebra.FinitePresentation (S.integer K) coord
  /-- The identification `K ⊗[𝒪_{K,S}] 𝓗 ≃ H` of the generic fibre with `H`. -/
  genericFiberEquiv : K ⊗[S.integer K] coord ≃ₐc[K] H

namespace SIntegerModel

attribute [instance] SIntegerModel.finitePresentation

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The integral points `𝓗(𝒪_v)` of a model at a place `v ∉ S`, as a subgroup of the local points
`G(K_v)`: the image of `Hom_{𝒪_{K,S}}(𝓗, 𝒪_v)` under the inclusion `𝒪_v → K_v` and the
identification of the generic fibre. -/
noncomputable def localPoints (v : HeightOneSpectrum R) (hv : v ∉ S) :
    Subgroup (AdelicPoints.LocalPoints R K H v) :=
  (pointsMap M.genericFiberEquiv (v.adicCompletionIntegersSubalgebra K hv)).range

/-- Unfolding lemma for `SIntegerModel.localPoints`. -/
theorem localPoints_def (v : HeightOneSpectrum R) (hv : v ∉ S) :
    M.localPoints v hv =
      (pointsMap M.genericFiberEquiv (v.adicCompletionIntegersSubalgebra K hv)).range :=
  (rfl)

/-- A local point `g ∈ G(K_v)` at a place `v ∉ S` is integral for the model exactly when its values
on the image of a generating family of the coordinate algebra `𝓗` lie in `𝒪_v`. -/
theorem mem_localPoints_iff_of_adjoin_eq_top (v : HeightOneSpectrum R) (hv : v ∉ S)
    {s : Set M.coord} (hs : Algebra.adjoin (S.integer K) s = ⊤)
    {g : AdelicPoints.LocalPoints R K H v} :
    g ∈ M.localPoints v hv ↔
      ∀ a ∈ s, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ v.adicCompletionIntegers K := by
  rw [localPoints_def, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_pointsMap_iff_of_adjoin_eq_top _ _ hs]
  simp only [HeightOneSpectrum.mem_adicCompletionIntegersSubalgebra]

/-- A local point `g ∈ G(K_v)` at a place `v ∉ S` is integral for the model exactly when its values
on the image of the coordinate algebra `𝓗` of the model lie in `𝒪_v`. -/
theorem mem_localPoints_iff (v : HeightOneSpectrum R) (hv : v ∉ S)
    {g : AdelicPoints.LocalPoints R K H v} :
    g ∈ M.localPoints v hv ↔
      ∀ a : M.coord, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ v.adicCompletionIntegers K := by
  simpa using M.mem_localPoints_iff_of_adjoin_eq_top v hv (Algebra.adjoin_univ _ _)

/-- The integral points `𝓗(𝒪_v) = Hom_{𝒪_{K,S}}(𝓗, 𝒪_v)` of a model at a place `v ∉ S` are
isomorphic to the subgroup `SIntegerModel.localPoints` of `G(K_v)`, by the inclusion
`𝒪_v → K_v`; in particular the map `𝓗(𝒪_v) → G(K_v)` is injective. -/
noncomputable def localPointsMulEquiv (v : HeightOneSpectrum R) (hv : v ∉ S) :
    WithConv (M.coord →ₐ[S.integer K] v.adicCompletionIntegersSubalgebra K hv) ≃*
      M.localPoints v hv :=
  MonoidHom.ofInjective (pointsMap_injective _ _)

/-- The isomorphism `SIntegerModel.localPointsMulEquiv` sends an integral point `x` to the local
point with value `x a` on the image of `1 ⊗ a`. -/
@[simp]
theorem localPointsMulEquiv_apply_one_tmul (v : HeightOneSpectrum R) (hv : v ∉ S)
    (x : WithConv (M.coord →ₐ[S.integer K] v.adicCompletionIntegersSubalgebra K hv))
    (a : M.coord) :
    (M.localPointsMulEquiv v hv x : AdelicPoints.LocalPoints R K H v)
        (M.genericFiberEquiv (1 ⊗ₜ a)) = x.ofConv a :=
  pointsMap_apply_one_tmul _ _ x a

/-- Let `φ : H' → H` be the coordinate map of a homomorphism `G → G'`, and `F` a map of coordinate
algebras of models `N` of `G'` and `M` of `G` inducing `φ` on the generic fibres. Then `G → G'`
carries the integral points of `M` to integral points of `N`, at the places outside the sets `S` and
`S'` away from which `M` and `N` are defined. -/
theorem localPoints_le_comap {H' : Type u} [CommRing H'] [HopfAlgebra K H']
    {S' : Set (HeightOneSpectrum R)} (N : SIntegerModel R K H' S') {φ : H' →ₐc[K] H}
    {F : N.coord → M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    (v : HeightOneSpectrum R) (hv : v ∉ S) (hv' : v ∉ S') :
    M.localPoints v hv ≤ (N.localPoints v hv').comap (BialgHom.mapDomain φ) := fun g hg ↦ by
  rw [Subgroup.mem_comap, mem_localPoints_iff]
  intro a
  rw [BialgHom.mapDomain_apply_apply, ← hF]
  exact (M.mem_localPoints_iff v hv).1 hg _

/-- Let `F` be the coordinate map of a homomorphism of integral models of `G` and `G'` away from
`S`, extending the homomorphism `G → G'` with coordinate map `φ`. If it is surjective on
`𝒪_v`-points for a place `v ∉ S`, then `G → G'` maps the subgroup of integral points of `G(K_v)`
onto that of `G'(K_v)`. -/
theorem map_localPoints_eq_of_surjective {H' : Type u} [CommRing H'] [HopfAlgebra K H']
    (N : SIntegerModel R K H' S) {φ : H' →ₐc[K] H} {F : N.coord →ₐc[S.integer K] M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    (v : HeightOneSpectrum R) (hv : v ∉ S)
    (h : Function.Surjective
      (BialgHom.mapDomain (A := v.adicCompletionIntegersSubalgebra K hv) F)) :
    (M.localPoints v hv).map (BialgHom.mapDomain φ) = N.localPoints v hv := by
  refine (Subgroup.map_le_iff_le_comap.2 (M.localPoints_le_comap N hF v hv hv)).antisymm ?_
  rw [localPoints_def, localPoints_def]
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, ⟨x, rfl⟩, M.genericFiberEquiv.mapDomain_pointsMap _ _ hF x⟩

/-- The restricting subgroup of the model at a finite place `v`: the integral points
`SIntegerModel.localPoints` for `v ∉ S`, and all of `G(K_v)` for `v ∈ S`. -/
noncomputable def level (v : HeightOneSpectrum R) : Subgroup (AdelicPoints.LocalPoints R K H v) :=
  open Classical in
  if hv : v ∈ S then ⊤ else M.localPoints v hv

/-- At a place of `S` the restricting subgroup is the whole group of local points. -/
@[simp]
theorem level_of_mem {v : HeightOneSpectrum R} (hv : v ∈ S) : M.level v = ⊤ := by
  simp [level, hv]

/-- At a place outside `S` the restricting subgroup is the group of integral points. -/
@[simp]
theorem level_of_notMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    M.level v = M.localPoints v hv := by
  simp [level, hv]

section Enlarge

variable (S' : Set (HeightOneSpectrum R)) [Algebra (S.integer K) (S'.integer K)]
  [IsScalarTower (S.integer K) (S'.integer K) K]

/-- The enlargement of an integral model away from `S` to a set `S'` of places whose integers
`𝒪_{K,S'}` are an algebra over `𝒪_{K,S}` compatibly with `K`, for instance a set `S' ⊇ S` with the
inclusion `Subalgebra.inclusion (Set.integer_mono K hS)`, which the compatibility with `K` forces
the algebra structure to be: the base change `𝒪_{K,S'} ⊗[𝒪_{K,S}] 𝓗` of the
coordinate algebra, with the generic fibre identified with `H` through
`K ⊗[𝒪_{K,S'}] (𝒪_{K,S'} ⊗[𝒪_{K,S}] 𝓗) ≃ K ⊗[𝒪_{K,S}] 𝓗`
(`SIntegerModel.enlarge_genericFiberEquiv_one_tmul`). Its integral points at the places outside
`S` and `S'` are those of the original model (`SIntegerModel.localPoints_enlarge`). -/
@[expose] noncomputable def enlarge : SIntegerModel R K H S' where
  coord := CommHopfAlgCat.baseChange (K := S'.integer K) M.coord
  finitePresentation := inferInstanceAs <|
    Algebra.FinitePresentation (S'.integer K) (S'.integer K ⊗[S.integer K] M.coord)
  genericFiberEquiv :=
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K) (S'.integer K) M.coord
      K).trans M.genericFiberEquiv

/-- The coordinate algebra of the enlargement is the base change of the coordinate algebra. -/
theorem enlarge_coord :
    (M.enlarge S').coord = CommHopfAlgCat.baseChange (K := S'.integer K) M.coord :=
  (rfl)

/-- The identification of the generic fibre of the enlargement is the tower isomorphism
`K ⊗[𝒪_{K,S'}] (𝒪_{K,S'} ⊗[𝒪_{K,S}] 𝓗) ≃ K ⊗[𝒪_{K,S}] 𝓗` followed by that of the original
model. -/
theorem enlarge_genericFiberEquiv :
    (M.enlarge S').genericFiberEquiv =
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K) (S'.integer K) M.coord
        K).trans M.genericFiberEquiv :=
  (rfl)

/-- The identification of the generic fibre of the enlargement sends `1 ⊗ (c ⊗ a)`, for an
`S'`-integer `c`, to the image of `c ⊗ a` under that of the original model. -/
@[simp]
theorem enlarge_genericFiberEquiv_one_tmul_tmul (c : S'.integer K) (a : M.coord) :
    (M.enlarge S').genericFiberEquiv (1 ⊗ₜ (c ⊗ₜ[S.integer K] a)) =
      M.genericFiberEquiv ((c : K) ⊗ₜ a) := by
  rw [enlarge_genericFiberEquiv]
  -- `rw [BialgEquiv.trans_apply]` fails here: the carrier of `(M.enlarge S').coord` is
  -- `𝒪_{K,S'} ⊗[𝒪_{K,S}] 𝓗` only after unfolding `CommHopfAlgCat.baseChange`, so the
  -- motive is not type-correct. State the unfolded goal, which `BialgEquiv.trans_apply` gives.
  change M.genericFiberEquiv (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K)
    (S'.integer K) M.coord K (1 ⊗ₜ (c ⊗ₜ[S.integer K] a))) = _
  simp [Algebra.smul_def]

/-- On the generators `1 ⊗ (1 ⊗ a)`, the identification of the generic fibre of the enlargement
agrees with that of the original model. -/
theorem enlarge_genericFiberEquiv_one_tmul (a : M.coord) :
    (M.enlarge S').genericFiberEquiv (1 ⊗ₜ ((1 : S'.integer K) ⊗ₜ[S.integer K] a)) =
      M.genericFiberEquiv (1 ⊗ₜ a) := by
  rw [enlarge_genericFiberEquiv_one_tmul_tmul, OneMemClass.coe_one]

/-- If a homomorphism of integral models away from `S` extends the homomorphism `G → G'` with
coordinate map `φ`, then so does its base change to the `S'`-integers, as a homomorphism of the
enlarged models. -/
theorem enlarge_genericFiberEquiv_one_tmul_baseChangeMap {H' : Type u} [CommRing H']
    [HopfAlgebra K H'] (N : SIntegerModel R K H' S) {φ : H' →ₐc[K] H} {F : N.coord ⟶ M.coord}
    (hF : ∀ a, M.genericFiberEquiv (1 ⊗ₜ F.hom a) = φ (N.genericFiberEquiv (1 ⊗ₜ a)))
    (a : (N.enlarge S').coord) :
    (M.enlarge S').genericFiberEquiv
        (1 ⊗ₜ (CommHopfAlgCat.baseChangeMap (K := S'.integer K) F).hom a) =
      φ ((N.enlarge S').genericFiberEquiv (1 ⊗ₜ a)) := by
  have h := congr($(Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_naturality
    (S'.integer K) K F.hom) (1 ⊗ₜ a))
  rw [enlarge_genericFiberEquiv, enlarge_genericFiberEquiv]
  -- As in `enlarge_genericFiberEquiv_one_tmul_tmul`, `BialgEquiv.trans_apply` cannot be rewritten
  -- with here. The composites in the goal and in `h` are evaluated by unfolding instead.
  exact (congrArg M.genericFiberEquiv h).trans
    (M.genericFiberEquiv.apply_map_id_eq_of_forall_one_tmul N.genericFiberEquiv hF _)

/-- The images `1 ⊗ a` of generators `a` of the coordinate algebra of a model generate the
coordinate algebra of its enlargement. -/
theorem adjoin_one_tmul_image_enlarge_eq_top {s : Set M.coord}
    (hs : Algebra.adjoin (S.integer K) s = ⊤) :
    Algebra.adjoin (S'.integer K) (A := (M.enlarge S').coord)
      ((fun a : M.coord ↦ (1 : S'.integer K) ⊗ₜ[S.integer K] a) '' s) = ⊤ :=
  Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ hs

/-- Enlarging the set of places of an integral model does not change its integral points at the
places outside both sets. -/
theorem localPoints_enlarge (v : HeightOneSpectrum R) (hv : v ∉ S') (hvS : v ∉ S) :
    (M.enlarge S').localPoints v hv = M.localPoints v hvS := by
  ext g
  rw [mem_localPoints_iff_of_adjoin_eq_top (M.enlarge S') v hv
    (M.adjoin_one_tmul_image_enlarge_eq_top S' (Algebra.adjoin_univ _ _)), mem_localPoints_iff]
  refine ⟨fun h a ↦ ?_, ?_⟩
  · simpa only [enlarge_genericFiberEquiv_one_tmul] using h _ ⟨a, Set.mem_univ a, rfl⟩
  · rintro h _ ⟨a, -, rfl⟩
    simpa only [enlarge_genericFiberEquiv_one_tmul] using h a

/-- Enlarging the set of places of an integral model does not change its restricting subgroups at
the places outside both sets. -/
theorem level_enlarge {v : HeightOneSpectrum R} (hv : v ∉ S') (hvS : v ∉ S) :
    (M.enlarge S').level v = M.level v := by
  rw [level_of_notMem _ hv, level_of_notMem _ hvS, localPoints_enlarge]

end Enlarge

section FiniteType

open CategoryTheory

/-- The coordinate Hopf algebra of an integral model, as a Hopf algebra of finite type over the
`S`-integers. -/
def finiteTypeCoord :
    FiniteTypeCommHopfAlgCat.{u, u} (S.integer K) :=
  ⟨M.coord, have := M.finitePresentation
    inferInstanceAs (Algebra.FiniteType (S.integer K) M.coord)⟩

@[simp]
theorem finiteTypeCoord_obj : M.finiteTypeCoord.obj = M.coord :=
  (rfl)

/-- The coordinate Hopf algebra of finite type of the enlargement of a model is the base change. -/
theorem finiteTypeCoord_enlarge (S' : Set (HeightOneSpectrum R))
    [Algebra (S.integer K) (S'.integer K)] [IsScalarTower (S.integer K) (S'.integer K) K] :
    (M.enlarge S').finiteTypeCoord =
      FiniteTypeCommHopfAlgCat.baseChange (K := S'.integer K) M.finiteTypeCoord :=
  (rfl)

/-- The generic fibre of an integral model, as an isomorphism of Hopf algebras of finite type. -/
noncomputable def finiteTypeGenericFiberIso [Algebra.FiniteType K H] :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) M.finiteTypeCoord ≅
      FiniteTypeCommHopfAlgCat.of K H :=
  FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso M.finiteTypeCoord_obj
    (B' := _root_.CommHopfAlgCat.of K H) rfl (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv)

/-- The isomorphism `finiteTypeGenericFiberIso` is the identification `genericFiberEquiv` of the
generic fibre of the model, up to the equality `finiteTypeCoord_obj` of coordinate algebras. -/
theorem finiteTypeGenericFiberIso_hom_hom [Algebra.FiniteType K H] :
    M.finiteTypeGenericFiberIso.hom.hom =
      eqToHom (congrArg (CommHopfAlgCat.baseChange (K := K)) M.finiteTypeCoord_obj) ≫
        (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv).hom := by
  simp [finiteTypeGenericFiberIso]

/-- An integral model with smooth coordinate algebra, as a smooth model of `G` over the
`S`-integers. -/
noncomputable def toSmoothModel [Algebra.FiniteType K H]
    (hM : Algebra.Smooth (S.integer K) M.coord) :
    SmoothModel (S.integer K) K (FiniteTypeCommHopfAlgCat.of K H) where
  coord := M.finiteTypeCoord
  smooth := by rwa [← M.finiteTypeCoord_obj] at hM
  genericFiberIso := M.finiteTypeGenericFiberIso

/-- The coordinate algebra of the smooth model is that of the integral model. -/
@[simp]
theorem toSmoothModel_coord [Algebra.FiniteType K H]
    (hM : Algebra.Smooth (S.integer K) M.coord) :
    (M.toSmoothModel hM).coord = M.finiteTypeCoord :=
  (rfl)

/-- The generic fibre isomorphism of the smooth model is `finiteTypeGenericFiberIso`, transported
along `toSmoothModel_coord`. -/
@[simp]
theorem toSmoothModel_genericFiberIso [Algebra.FiniteType K H]
    (hM : Algebra.Smooth (S.integer K) M.coord) :
    (M.toSmoothModel hM).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := K))
        (M.toSmoothModel_coord hM)) ≪≫ M.finiteTypeGenericFiberIso := by
  -- `toSmoothModel_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

/-- The points of the smooth model with values in a subalgebra `B` of a `K`-algebra `L` are the
points of `M` with values in `B`. -/
theorem pointsIn_toSmoothModel [Algebra.FiniteType K H]
    (hM : Algebra.Smooth (S.integer K) M.coord) {L : Type*} [CommRing L] [Algebra K L]
    (B : Subalgebra (S.integer K) L) :
    (M.toSmoothModel hM).pointsIn B = (pointsMap M.genericFiberEquiv B).range := by
  -- `finiteTypeCoord_obj` identifies the coordinate algebras; state the claim for any algebra `C`
  -- equal to `M.coord`, so that the equality can be eliminated.
  have key {C : CommHopfAlgCat.{u} (S.integer K)} (h : C = M.coord) (g : WithConv (H →ₐ[K] L)) :
      (∀ a : C, g ((eqToHom (congrArg (CommHopfAlgCat.baseChange (K := K)) h) ≫
        (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv).hom).hom (1 ⊗ₜ a)) ∈ B) ↔
      ∀ a : M.coord, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ B := by
    subst h
    simp
  ext g
  rw [SmoothModel.mem_pointsIn_iff_of_genericFiberIso_eq _ _ (M.toSmoothModel_coord hM)
    (M.toSmoothModel_genericFiberIso hM) (Algebra.adjoin_univ _ _), MonoidHom.mem_range,
    ← MonoidHom.mem_mrange, mem_mrange_pointsMap_iff, ← key M.finiteTypeCoord_obj g,
    ← finiteTypeGenericFiberIso_hom_hom]
  simp only [Set.mem_univ, true_implies, FiniteTypeCommHopfAlgCat.toBialgHom]

/-- The points of the smooth model with values in `𝒪_v` are the integral points at `v`. -/
@[simp]
theorem pointsIn_toSmoothModel_eq_localPoints [Algebra.FiniteType K H]
    (hM : Algebra.Smooth (S.integer K) M.coord) {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (M.toSmoothModel hM).pointsIn (v.adicCompletionIntegersSubalgebra K hv) =
      M.localPoints v hv := by
  rw [pointsIn_toSmoothModel, localPoints_def]

end FiniteType

/-- **Existence of integral models.** A finitely generated commutative Hopf algebra `H` over the
fraction field `K` of a Dedekind domain `R` has an integral model away from every set `S` of
places containing a suitable finite set `S₀` (Conrad, Theorem 3.4(1)). -/
theorem exists_finset_nonempty [Algebra.FiniteType K H] :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ S →
      Nonempty (SIntegerModel R K H S) := by
  obtain ⟨S₀, hS₀⟩ := CommHopfAlgCat.exists_finset_bialgEquiv_baseChange (R := R) (K := K) (H := H)
  refine ⟨S₀, fun S hS ↦ ?_⟩
  obtain ⟨𝓗, h𝓗, ⟨e⟩⟩ := hS₀ S hS
  exact ⟨⟨𝓗, h𝓗, e⟩⟩

/-- **Integral models exist away from every set of places.** An affine group of finite type over
the fraction field `K` of a Dedekind domain has an integral model away from any set `S` of places,
in particular over the Dedekind domain itself (`S = ∅`). -/
theorem nonempty [Algebra.FiniteType K H] (S : Set (HeightOneSpectrum R)) :
    Nonempty (SIntegerModel R K H S) := by
  obtain ⟨𝓗, -, h𝓗, ⟨e⟩⟩ := CommHopfAlgCat.exists_flat_bialgEquiv_baseChange (S.integer K) K H
  exact ⟨⟨𝓗, h𝓗, e⟩⟩

include M in
/-- The generic fibre of an integral model is of finite type. -/
theorem finiteType : Algebra.FiniteType K H :=
  .of_surjective (M.genericFiberEquiv : K ⊗[S.integer K] M.coord →ₐ[K] H)
    M.genericFiberEquiv.surjective

end SIntegerModel

end TauCeti.IntegralModel
