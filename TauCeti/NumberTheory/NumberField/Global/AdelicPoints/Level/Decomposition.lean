/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.InfiniteTranslation
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.ClassSet
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation
import TauCeti.Topology.Algebra.GroupAction.Quotient.CosetSpace
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.Quotient

/-!
# The decomposition of a level quotient into arithmetic quotients

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
let `U` be an open subgroup of the finite adelic points `G(𝔸_{K,f})`, and let `K_∞` be a subgroup of
the infinite points `G(K_∞)`. Let the family `x i` represent each double coset in the class set
`G(K)\G(𝔸_{K,f})/U` once. The level quotient `X_U = G(K)\G(𝔸_K)/K_∞U`
(`TauCeti.AdelicPoints.LevelQuotient U K_∞`) is the disjoint union of arithmetic quotients

`⊔_i Γ_{x_i,U}\G(K_∞)/K_∞ ≃ X_U`, `[g] ↦ [(g, x_i)]`,

where `Γ_{x,U} = G(K) ∩ x U x⁻¹` (`TauCeti.AdelicPoints.levelArithmetic x U`) acts on `G(K_∞)` by
left multiplication. This is a homeomorphism, and the summand of `i` is the fibre of `X_U` over the
double coset of `x_i`. For trivial `K_∞` it reads `⊔_i Γ_{x_i,U}\G(K_∞) ≃ G(K)\G(𝔸_K)/U`, and it is
equivariant for the right action of `G(K_∞)`.

The class set is not assumed to be finite, and `U` is not assumed to be compact. The summands can be
disconnected, so they need not be the connected components of `X_U`.

The proof identifies `X_U` with the arithmetic locally symmetric space
`G(K)\(G(K_∞)/K_∞ × G(𝔸_{K,f})/U)` and applies the decomposition
`TauCeti.AdelicPoints.LocallySymmetricSpace.sigmaFiberHomeomorph` of such spaces. The identification
is compatible with level maps and with Hecke translations.

## Main declarations

* `TauCeti.AdelicPoints.LevelQuotient.locallySymmetricSpaceHomeomorph`: the homeomorphism
  `X_U ≃ₜ G(K)\(G(K_∞)/K_∞ × G(𝔸_{K,f})/U)`, and
  `TauCeti.AdelicPoints.LevelQuotient.locallySymmetricSpaceHomeomorph_levelMap`,
  `TauCeti.AdelicPoints.LevelQuotient.locallySymmetricSpaceHomeomorph_translate`, its compatibility
  with level maps and Hecke translations.
* `TauCeti.AdelicPoints.LevelQuotient.fiberMap`: the map `Γ_{x,U}\G(K_∞)/K_∞ → X_U`. It is
  injective, its image is the fibre over the double coset of `x`
  (`TauCeti.AdelicPoints.LevelQuotient.range_fiberMap`), and it is an open embedding for open `U`
  (`TauCeti.AdelicPoints.LevelQuotient.isOpenEmbedding_fiberMap`).
* `TauCeti.AdelicPoints.LevelQuotient.mk_infiniteEmbed_mul_finiteEmbed_eq_iff`: `(g, x)` and
  `(g', x)` have the same class exactly when `g' = γ g k` with `γ ∈ Γ_{x,U}` and `k ∈ K_∞`.
* `TauCeti.AdelicPoints.LevelQuotient.sigmaFiberHomeomorph`: the decomposition of `X_U`, and
  `TauCeti.AdelicPoints.LevelQuotient.fiberHomeomorph` for a class set with one element.
* `TauCeti.AdelicPoints.LevelQuotient.translateInfinite_fiberMap_mk`,
  `TauCeti.AdelicPoints.LevelQuotient.translate_fiberMap_mk`,
  `TauCeti.AdelicPoints.LevelQuotient.levelMap_fiberMap_mul`: the effect of right translations and
  of level maps on the summands.
* `TauCeti.AdelicPoints.LevelQuotient.sigmaBotHomeomorph`: the decomposition for trivial `K_∞`, and
  `TauCeti.AdelicPoints.LevelQuotient.sigmaBotHomeomorph_smul`, its equivariance under `G(K_∞)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, p. 13.
-/

public section

open IsDedekindDomain MulAction MulOpposite Topology

namespace TauCeti.AdelicPoints.LevelQuotient

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {U U' : Subgroup (FiniteAdelicPoints R K H)} {Kinf Kinf' : Subgroup (InfinitePoints K H)}

/-! ### The level quotient as an orbit space -/

variable (U Kinf) in
/-- Sending an adelic point to its infinite and finite components modulo `K_∞` and `U` is an open
quotient map onto `G(K)\(G(K_∞)/K_∞ × G(𝔸_{K,f})/U)`. -/
private theorem isOpenQuotientMap_locallySymmetricSpaceMk :
    IsOpenQuotientMap fun x : AdelicPoints R K H ↦
      LocallySymmetricSpace.mk U (infiniteProjection R K H x : InfinitePoints K H ⧸ Kinf)
        (finiteProjection R K H x) := by
  convert (LocallySymmetricSpace.isOpenQuotientMap_mk (InfinitePoints K H ⧸ Kinf) U).comp
    (((QuotientGroup.isOpenQuotientMap_mk (N := Kinf)).prodMap .id).comp
      (prodContinuousMulEquiv R K H).toHomeomorph.isOpenQuotientMap) using 1
  ext x
  rw [Function.comp_apply, Function.comp_apply, ContinuousMulEquiv.toHomeomorph_eq_ofClass,
    Homeomorph.coe_ofClass, prodContinuousMulEquiv_apply, Prod.map_apply, id]

/-- Two adelic points have the same class in `X_U` exactly when their components modulo `K_∞` and
`U` lie in the same orbit of `G(K)`. -/
private theorem mk_eq_mk_iff_locallySymmetricSpaceMk {x y : AdelicPoints R K H} :
    mk U Kinf x = mk U Kinf y ↔
      LocallySymmetricSpace.mk U (infiniteProjection R K H x : InfinitePoints K H ⧸ Kinf)
          (finiteProjection R K H x) =
        LocallySymmetricSpace.mk U (infiniteProjection R K H y : InfinitePoints K H ⧸ Kinf)
          (finiteProjection R K H y) := by
  rw [mk_eq_mk_iff_projection, LocallySymmetricSpace.mk_eq_mk_iff]
  refine exists_congr fun γ ↦ ?_
  rw [rational_smul_infinitePoints_mk, eq_comm (a := (infiniteProjection R K H y : _ ⧸ Kinf)),
    QuotientGroup.eq]
  constructor
  · rintro ⟨k, hk, u, hu, hinf, hf⟩
    exact ⟨u, hu, by rwa [hinf, inv_mul_cancel_left], hf⟩
  · rintro ⟨u, hu, hinf, hf⟩
    exact ⟨_, hinf, u, hu, (mul_inv_cancel_left _ _).symm, hf⟩

variable (U Kinf) in
/-- **The level quotient as a locally symmetric space**: `[x] ↦ [x_∞ K_∞, x_f]_U` is a
homeomorphism `G(K)\G(𝔸_K)/K_∞U ≃ G(K)\(G(K_∞)/K_∞ × G(𝔸_{K,f})/U)`. -/
noncomputable def locallySymmetricSpaceHomeomorph :
    LevelQuotient U Kinf ≃ₜ LocallySymmetricSpace (InfinitePoints K H ⧸ Kinf) U :=
  ((isOpenQuotientMap_mk U Kinf).isQuotientMap.homeomorph
      (f := ⟨_, continuous_mk U Kinf⟩)).symm.trans <|
    (Homeomorph.Quotient.congrRight fun x y ↦ by
      rw [Setoid.ker_def, Setoid.ker_def, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
        mk_eq_mk_iff_locallySymmetricSpaceMk]).trans <|
    (isOpenQuotientMap_locallySymmetricSpaceMk U Kinf).isQuotientMap.homeomorph
      (f := ⟨_, (isOpenQuotientMap_locallySymmetricSpaceMk U Kinf).continuous⟩)

/-- The class of `x` corresponds to `[x_∞ K_∞, x_f]_U`. -/
@[simp]
theorem locallySymmetricSpaceHomeomorph_mk (x : AdelicPoints R K H) :
    locallySymmetricSpaceHomeomorph U Kinf (mk U Kinf x) =
      LocallySymmetricSpace.mk U (infiniteProjection R K H x : InfinitePoints K H ⧸ Kinf)
        (finiteProjection R K H x) := by
  have h : ((isOpenQuotientMap_mk U Kinf).isQuotientMap.homeomorph
      (f := ⟨_, continuous_mk U Kinf⟩)).symm (mk U Kinf x) = Quotient.mk _ x := by
    rw [Homeomorph.symm_apply_eq, IsQuotientMap.homeomorph_apply (f := ⟨_, _⟩), Setoid.kerLift_mk,
      ContinuousMap.coe_mk]
  rw [locallySymmetricSpaceHomeomorph, Homeomorph.trans_apply, h, Homeomorph.trans_apply,
    Homeomorph.Quotient.congrRight_mk, IsQuotientMap.homeomorph_apply (f := ⟨_, _⟩),
    Setoid.kerLift_mk, ContinuousMap.coe_mk]

/-- The point `[g K_∞, x]_U` corresponds to the class of the adelic point `(g, x)`. -/
@[simp]
theorem locallySymmetricSpaceHomeomorph_symm_mk (g : InfinitePoints K H)
    (x : FiniteAdelicPoints R K H) :
    (locallySymmetricSpaceHomeomorph U Kinf).symm
        (LocallySymmetricSpace.mk U (g : InfinitePoints K H ⧸ Kinf) x) =
      mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H x) := by
  simp [Homeomorph.symm_apply_eq]

/-- The two projections to the class set `G(K)\G(𝔸_{K,f})/U` agree. -/
@[simp]
theorem toClassSet_locallySymmetricSpaceHomeomorph (q : LevelQuotient U Kinf) :
    LocallySymmetricSpace.toClassSet (locallySymmetricSpaceHomeomorph U Kinf q) =
      toClassSet U Kinf q := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-- Under the identification with a locally symmetric space, the level map `X_{U'} → X_U` for fixed
`K_∞` is the level map of locally symmetric spaces. -/
theorem locallySymmetricSpaceHomeomorph_levelMap (hU : U' ≤ U) (q : LevelQuotient U' Kinf) :
    locallySymmetricSpaceHomeomorph U Kinf (levelMap hU le_rfl q) =
      LocallySymmetricSpace.levelMap hU (locallySymmetricSpaceHomeomorph U' Kinf q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-- Under the identification with a locally symmetric space, the Hecke translation by `g` is the
Hecke translation by `g` of locally symmetric spaces. -/
theorem locallySymmetricSpaceHomeomorph_translate (g : FiniteAdelicPoints R K H)
    (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) (q : LevelQuotient U' Kinf) :
    locallySymmetricSpaceHomeomorph U Kinf (translate g hg q) =
      LocallySymmetricSpace.translate g hg (locallySymmetricSpaceHomeomorph U' Kinf q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-! ### The pieces of the level quotient -/

variable (U Kinf) in
/-- The map `Γ_{x,U}\G(K_∞)/K_∞ → X_U`, `[g] ↦ [(g, x)]`, for `Γ_{x,U} = G(K) ∩ x U x⁻¹`. -/
noncomputable def fiberMap (x : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic x U) (InfinitePoints K H ⧸ Kinf) → LevelQuotient U Kinf :=
  (locallySymmetricSpaceHomeomorph U Kinf).symm ∘ LocallySymmetricSpace.fiberMap U x

/-- The map `Γ_{x,U}\G(K_∞)/K_∞ → X_U` sends the class of `g` to the class of the adelic point
`(g, x)`. -/
@[simp]
theorem fiberMap_mk (x : FiniteAdelicPoints R K H) (g : InfinitePoints K H) :
    fiberMap U Kinf x (Quotient.mk _ (g : InfinitePoints K H ⧸ Kinf)) =
      mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H x) := by
  rw [fiberMap, Function.comp_apply, LocallySymmetricSpace.fiberMap_mk,
    locallySymmetricSpaceHomeomorph_symm_mk]

/-- The map `Γ_{x,U}\G(K_∞)/K_∞ → X_U` is injective. -/
theorem fiberMap_injective (x : FiniteAdelicPoints R K H) :
    Function.Injective (fiberMap U Kinf x) :=
  (locallySymmetricSpaceHomeomorph U Kinf).symm.injective.comp
    (LocallySymmetricSpace.fiberMap_injective x)

/-- The points of `Γ_{x,U}\G(K_∞)/K_∞` lie over the double coset of `x`. -/
@[simp]
theorem toClassSet_fiberMap (x : FiniteAdelicPoints R K H)
    (q : orbitRel.Quotient (levelArithmetic x U) (InfinitePoints K H ⧸ Kinf)) :
    toClassSet U Kinf (fiberMap U Kinf x q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x := by
  rw [fiberMap, Function.comp_apply, ← toClassSet_locallySymmetricSpaceHomeomorph,
    Homeomorph.apply_symm_apply, LocallySymmetricSpace.toClassSet_fiberMap]

/-- The image of `Γ_{x,U}\G(K_∞)/K_∞` in `X_U` is the fibre over the double coset of `x`. -/
theorem range_fiberMap (x : FiniteAdelicPoints R K H) :
    Set.range (fiberMap U Kinf x) =
      toClassSet U Kinf ⁻¹' {DoubleCoset.mk (finiteDiagonal R K H).range U x} := by
  rw [fiberMap, Set.range_comp, LocallySymmetricSpace.range_fiberMap, Homeomorph.image_symm]
  ext q
  simp

/-- For open `U`, the space `Γ_{x,U}\G(K_∞)/K_∞` is an open subspace of `X_U`. -/
theorem isOpenEmbedding_fiberMap (hU : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (x : FiniteAdelicPoints R K H) : IsOpenEmbedding (fiberMap U Kinf x) :=
  (locallySymmetricSpaceHomeomorph U Kinf).symm.isOpenEmbedding.comp
    (LocallySymmetricSpace.isOpenEmbedding_fiberMap hU x)

/-- **Points within a piece** are identified exactly by the arithmetic group on the left and `K_∞`
on the right: `[(g, x)] = [(g', x)]` exactly when `g' = γ g k` with `γ ∈ Γ_{x,U}` and
`k ∈ K_∞`. -/
theorem mk_infiniteEmbed_mul_finiteEmbed_eq_iff {x : FiniteAdelicPoints R K H}
    {g g' : InfinitePoints K H} :
    mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H x) =
        mk U Kinf (infiniteEmbed R K H g' * finiteEmbed R K H x) ↔
      ∃ γ ∈ levelArithmetic x U, ∃ k ∈ Kinf, g' = infiniteDiagonal K H γ * g * k := by
  simp only [mk_eq_mk_iff_projection, map_mul, infiniteProjection_infiniteEmbed,
    infiniteProjection_finiteEmbed, finiteProjection_infiniteEmbed, finiteProjection_finiteEmbed,
    one_mul, mul_one, mem_levelArithmetic_iff]
  constructor
  · rintro ⟨γ, k, hk, u, hu, hinf, hf⟩
    have h : x⁻¹ * finiteDiagonal R K H γ * x = u⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by rw [mul_assoc, mul_assoc, ← mul_assoc _ x u, ← hf,
        inv_mul_cancel]
    exact ⟨γ, h ▸ U.inv_mem hu, k, hk, hinf⟩
  · rintro ⟨γ, hγ, k, hk, rfl⟩
    exact ⟨γ, k, hk, _, U.inv_mem hγ, rfl, by group⟩

/-- **Level maps on the pieces.** Let `U' ≤ U` and `K_∞' ≤ K_∞`, and let `γ ∈ G(K)` and `u ∈ U`. The
level map `X_{U'} → X_U` carries the piece of `γ x u` to the piece of `x` by `[g] ↦ [γ⁻¹ g]`. For
equal levels this is the change of representative of a double coset. -/
theorem levelMap_fiberMap_mul (hU : U' ≤ U) (hK : Kinf' ≤ Kinf) (γ : WithConv (H →ₐ[K] K))
    (x : FiniteAdelicPoints R K H) {u : FiniteAdelicPoints R K H} (hu : u ∈ U)
    (g : InfinitePoints K H) :
    levelMap hU hK (fiberMap U' Kinf' (finiteDiagonal R K H γ * x * u) (Quotient.mk _ g)) =
      fiberMap U Kinf x (Quotient.mk _ ((infiniteDiagonal K H γ)⁻¹ * g : InfinitePoints K H)) := by
  -- Enlarge `K_∞'` to `K_∞` on representatives, then change `U'` to `U` in the orbit spaces.
  rw [fiberMap_mk, levelMap_mk, ← levelMap_mk hU le_rfl, ← fiberMap_mk,
    ← (locallySymmetricSpaceHomeomorph U Kinf).injective.eq_iff,
    locallySymmetricSpaceHomeomorph_levelMap,
    fiberMap, fiberMap, Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, LocallySymmetricSpace.levelMap_fiberMap_mul hU γ x hu,
    rational_smul_infinitePoints_mk, map_inv]

/-- **Equivariance of the pieces.** Right translation by `h ∈ G(K_∞)` maps the piece of `x` to
the piece of `x` by `[g] ↦ [g h]`. -/
theorem translateInfinite_fiberMap_mk (h : InfinitePoints K H)
    (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) (x : FiniteAdelicPoints R K H)
    (g : InfinitePoints K H) :
    translateInfinite h hh (fiberMap U Kinf' x (Quotient.mk _ g)) =
      fiberMap U Kinf x (Quotient.mk _ (g * h : InfinitePoints K H)) := by
  simp only [fiberMap_mk, translateInfinite_mk, map_mul, mul_assoc,
    (commute_infiniteEmbed_finiteEmbed h x).eq]

/-- The Hecke translation by `g` carries the piece of `x` to the piece of `x g`, by the identity on
representatives. -/
theorem translate_fiberMap_mk (g : FiniteAdelicPoints R K H)
    (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) (x : FiniteAdelicPoints R K H) (y : InfinitePoints K H) :
    translate g hg (fiberMap U' Kinf x (Quotient.mk _ y)) =
      fiberMap U Kinf (x * g) (Quotient.mk _ y) := by
  simp only [fiberMap_mk, translate_mk, map_mul, mul_assoc]

/-! ### The decomposition -/

section Decomposition

variable {ι : Type*}

/-- **The component decomposition of a level quotient.** Let `U` be open and let the family `x i`
represent each double coset in `G(K)\G(𝔸_{K,f})/U` once. The maps `[g] ↦ [(g, x_i)]` form a
homeomorphism from the disjoint union of the spaces `Γ_{x_i,U}\G(K_∞)/K_∞` onto
`X_U = G(K)\G(𝔸_K)/K_∞U`. -/
noncomputable def sigmaFiberHomeomorph (Kinf : Subgroup (InfinitePoints K H))
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : ι → FiniteAdelicPoints R K H)
    (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i)) :
    (Σ i, orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H ⧸ Kinf)) ≃ₜ
      LevelQuotient U Kinf :=
  (LocallySymmetricSpace.sigmaFiberHomeomorph hU x hx).trans
    (locallySymmetricSpaceHomeomorph U Kinf).symm

variable (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : ι → FiniteAdelicPoints R K H)
  (hx : Function.Bijective fun i ↦ DoubleCoset.mk (finiteDiagonal R K H).range U (x i))

/-- On the summand of `i` the decomposition is the map `Γ_{x_i,U}\G(K_∞)/K_∞ → X_U`. -/
theorem sigmaFiberHomeomorph_apply (i : ι)
    (q : orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H ⧸ Kinf)) :
    sigmaFiberHomeomorph Kinf hU x hx ⟨i, q⟩ = fiberMap U Kinf (x i) q := by
  rw [sigmaFiberHomeomorph, Homeomorph.trans_apply,
    LocallySymmetricSpace.sigmaFiberHomeomorph_apply, fiberMap, Function.comp_apply]

/-- The decomposition sends the class of `g` in the summand of `i` to the class of the adelic point
`(g, x_i)`. -/
@[simp]
theorem sigmaFiberHomeomorph_mk (i : ι) (g : InfinitePoints K H) :
    sigmaFiberHomeomorph Kinf hU x hx ⟨i, Quotient.mk _ (g : InfinitePoints K H ⧸ Kinf)⟩ =
      mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H (x i)) :=
  (sigmaFiberHomeomorph_apply hU x hx i _).trans (fiberMap_mk (x i) g)

/-- The inverse of the decomposition sends the class of the adelic point `(g, x_i)` to the class of
`g` in the summand of `i`. -/
@[simp]
theorem sigmaFiberHomeomorph_symm_mk (i : ι) (g : InfinitePoints K H) :
    (sigmaFiberHomeomorph Kinf hU x hx).symm
        (mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H (x i))) =
      ⟨i, Quotient.mk _ (g : InfinitePoints K H ⧸ Kinf)⟩ := by
  rw [Homeomorph.symm_apply_eq, sigmaFiberHomeomorph_mk]

/-- **Different class indices stay separate**: a point in the summand of `i` maps to the double
coset of `x i` in the class set. -/
@[simp]
theorem toClassSet_sigmaFiberHomeomorph
    (q : Σ i, orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H ⧸ Kinf)) :
    toClassSet U Kinf (sigmaFiberHomeomorph Kinf hU x hx q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U (x q.1) := by
  rw [sigmaFiberHomeomorph_apply, toClassSet_fiberMap]

/-- **A single class.** If `U` is open and `G(K)\G(𝔸_{K,f})/U` is a single point, for example by
strong approximation, then `X_U` is the arithmetic quotient `Γ_{x,U}\G(K_∞)/K_∞` for any finite
adelic point `x`. -/
noncomputable def fiberHomeomorph [Subsingleton (ClassSet U)] (Kinf : Subgroup (InfinitePoints K H))
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) (x : FiniteAdelicPoints R K H) :
    orbitRel.Quotient (levelArithmetic x U) (InfinitePoints K H ⧸ Kinf) ≃ₜ LevelQuotient U Kinf :=
  (LocallySymmetricSpace.fiberHomeomorph hU x).trans (locallySymmetricSpaceHomeomorph U Kinf).symm

/-- For a single class the homeomorphism is the map `Γ_{x,U}\G(K_∞)/K_∞ → X_U`. -/
@[simp]
theorem fiberHomeomorph_apply [Subsingleton (ClassSet U)] (y : FiniteAdelicPoints R K H)
    (q : orbitRel.Quotient (levelArithmetic y U) (InfinitePoints K H ⧸ Kinf)) :
    fiberHomeomorph Kinf hU y q = fiberMap U Kinf y q := by
  rw [fiberHomeomorph, Homeomorph.trans_apply, LocallySymmetricSpace.fiberHomeomorph_apply,
    fiberMap, Function.comp_apply]

/-- For a single class the inverse homeomorphism sends the class of the adelic point `(g, y)` to the
class of `g`. -/
@[simp]
theorem fiberHomeomorph_symm_mk [Subsingleton (ClassSet U)] (y : FiniteAdelicPoints R K H)
    (g : InfinitePoints K H) :
    (fiberHomeomorph Kinf hU y).symm
        (mk U Kinf (infiniteEmbed R K H g * finiteEmbed R K H y)) =
      Quotient.mk _ (g : InfinitePoints K H ⧸ Kinf) := by
  rw [Homeomorph.symm_apply_eq, fiberHomeomorph_apply, fiberMap_mk]

/-! ### Trivial archimedean level -/

/-- **The component decomposition with trivial archimedean level.** Let `U` be open and let the
family `x i` represent each double coset in `G(K)\G(𝔸_{K,f})/U` once. The maps `[g] ↦ [(g, x_i)]`
form a homeomorphism from the disjoint union of the arithmetic quotients `Γ_{x_i,U}\G(K_∞)` onto
`G(K)\G(𝔸_K)/U`. It is equivariant for the right action of `G(K_∞)`
(`TauCeti.AdelicPoints.LevelQuotient.sigmaBotHomeomorph_smul`). -/
noncomputable def sigmaBotHomeomorph :
    (Σ i, orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H)) ≃ₜ
      LevelQuotient U (⊥ : Subgroup (InfinitePoints K H)) :=
  (Homeomorph.sigmaCongrRight fun i ↦
      TauCeti.MulAction.orbitRelQuotientQuotientBotHomeomorph fun γ g ↦ by
        rw [Subgroup.smul_def, Subgroup.smul_def, MulAction.Quotient.smul_mk]).trans
    (sigmaFiberHomeomorph ⊥ hU x hx)

/-- The decomposition sends the orbit of `g` in the summand of `i` to the class of the adelic point
`(g, x_i)`. -/
@[simp]
theorem sigmaBotHomeomorph_mk (i : ι) (g : InfinitePoints K H) :
    sigmaBotHomeomorph hU x hx ⟨i, Quotient.mk _ g⟩ =
      mk U ⊥ (infiniteEmbed R K H g * finiteEmbed R K H (x i)) := by
  rw [sigmaBotHomeomorph, Homeomorph.trans_apply, Homeomorph.sigmaCongrRight_apply,
    TauCeti.MulAction.orbitRelQuotientQuotientBotHomeomorph_mk, sigmaFiberHomeomorph_mk]

/-- The inverse of the decomposition sends the class of the adelic point `(g, x_i)` to the orbit of
`g` in the summand of `i`. -/
@[simp]
theorem sigmaBotHomeomorph_symm_mk (i : ι) (g : InfinitePoints K H) :
    (sigmaBotHomeomorph hU x hx).symm
        (mk U ⊥ (infiniteEmbed R K H g * finiteEmbed R K H (x i))) =
      ⟨i, Quotient.mk _ g⟩ := by
  rw [Homeomorph.symm_apply_eq, sigmaBotHomeomorph_mk]

/-- For trivial `K_∞` too, a point in the summand of `i` maps to the double coset of `x i` in the
class set. -/
@[simp]
theorem toClassSet_sigmaBotHomeomorph
    (q : Σ i, orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H)) :
    toClassSet U ⊥ (sigmaBotHomeomorph hU x hx q) =
      DoubleCoset.mk (finiteDiagonal R K H).range U (x q.1) := by
  rw [sigmaBotHomeomorph, Homeomorph.trans_apply, toClassSet_sigmaFiberHomeomorph,
    Homeomorph.sigmaCongrRight_apply]

/-- **Equivariance**: the decomposition `⊔_i Γ_{x_i,U}\G(K_∞) ≃ G(K)\G(𝔸_K)/U` commutes with the
right action of `G(K_∞)`, which acts on each `Γ_{x_i,U}\G(K_∞)` by right multiplication. -/
theorem sigmaBotHomeomorph_smul (h : (InfinitePoints K H)ᵐᵒᵖ)
    (q : Σ i, orbitRel.Quotient (levelArithmetic (x i) U) (InfinitePoints K H)) :
    sigmaBotHomeomorph hU x hx (h • q) = h • sigmaBotHomeomorph hU x hx q := by
  obtain ⟨i, q⟩ := q
  induction q using Quotient.inductionOn with | h g =>
  rw [Sigma.smul_mk, orbitRel.Quotient.smul_mk, sigmaBotHomeomorph_mk, sigmaBotHomeomorph_mk,
    op_smul_mk, smul_eq_mul_unop, map_mul, mul_assoc, mul_assoc,
    (commute_infiniteEmbed_finiteEmbed _ _).eq]

end Decomposition

end TauCeti.AdelicPoints.LevelQuotient
