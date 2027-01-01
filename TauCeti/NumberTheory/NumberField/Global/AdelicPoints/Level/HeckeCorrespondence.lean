/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Conjugates
public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
public import TauCeti.RepresentationTheory.Induction.Mackey.Topology

/-!
# Hecke correspondences between level quotients

Let `G = Spec H` be an affine group over the fraction field `K` of a Dedekind domain. For levels
`U, V ≤ G(𝔸_{K,f})`, an archimedean level `K_∞` and `g ∈ G(𝔸_{K,f})`, let `U_g = U ∩ gVg⁻¹`, which
is `TauCeti.mackeySubgroup g V U`. The **Hecke correspondence** `T_g` from `X_U` to `X_V` is the
pair of maps

`X_U ←p₁ X_{U_g} →p₂ X_V`, with `p₁ [x] = [x]` and `p₂ [x] = [x g]`,

between the level quotients `X_U = G(K)\G(𝔸_K)/K_∞U`. The classical case is `U = V`. Two levels cost
nothing, and they make the symmetry visible: `p₂` is the first map of the correspondence `T_{g⁻¹}`
from `X_V` to `X_U`, after the Hecke translation `X_{U_g} ≃ X_{V_{g⁻¹}}`, `[x] ↦ [x g]`. So every
statement about `p₁` gives one about `p₂`.

The correspondence depends only on the double coset `UgV`: it relates `[x]` to the points `[x h]`
with `h ∈ UgV`, and the spaces `X_{U_g}` of two representatives are homeomorphic over `X_U × X_V`.
Now let `K` be a number field, let `G` be of finite type and let `U` and `K_∞ ∩ G(𝔸_K)^1` be
compact. If the arithmetic group `G(K) ∩ x U x⁻¹` is torsion free, for instance at a neat level `U`,
the fibre of `p₁` over `[x]` is the set of left cosets `hV` in `UgV`, and `p₂` sends the point of
`hV` to `[x h]`. Hence, when `UgV` is a finite union of left cosets of `V`, for instance for `V`
open, pulling back a function along `p₂` and summing over the fibre of `p₁` is the action of the
double coset `UgV` by the sum over its left cosets. If all these arithmetic groups are torsion free,
`V` is open, `K_∞` is closed and `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`, then `p₁` is a finite
covering. Its degree `[U : U ∩ gVg⁻¹]` is the number of left cosets of `V` in `UgV`, the degree
`HeckeCoset.degree` of the double coset; for `U = V` this is its degree in the Hecke ring of `U`.

## Main definitions

* `TauCeti.AdelicPoints.LevelQuotient.heckeFst`, `TauCeti.AdelicPoints.LevelQuotient.heckeSnd`: the
  two maps `p₁` and `p₂` of the Hecke correspondence `T_g`.
* `TauCeti.AdelicPoints.LevelQuotient.heckeTranspose`: the homeomorphism `X_{U_g} ≃ₜ X_{V_{g⁻¹}}`
  that exchanges the maps of `T_g` and `T_{g⁻¹}`.
* `TauCeti.AdelicPoints.LevelQuotient.heckeCongr`: the homeomorphism `X_{U_{ugv}} ≃ₜ X_{U_g}` over
  `X_U × X_V`, for `u ∈ U` and `v ∈ V`.
* `TauCeti.AdelicPoints.LevelQuotient.heckeFiberEquiv`: the left cosets of `V` in `UgV` are the
  fibre of `p₁`.

## Main results

* `TauCeti.AdelicPoints.LevelQuotient.exists_heckeFst_eq_and_heckeSnd_eq_iff`: the points related by
  `T_g`.
* `TauCeti.AdelicPoints.LevelQuotient.exists_homeomorph_heckeFst_comp_eq_and_heckeSnd_comp_eq_of_mem_doubleCoset`:
  `T_g` depends only on `UgV`.
* `TauCeti.AdelicPoints.LevelQuotient.exists_homeomorph_heckeFst_comp_eq_and_translate_comp_heckeSnd_comp_eq`:
  `T_{gz}` is `T_g` followed by the translation by `z`.
* `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_heckeFst`,
  `TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_heckeSnd`: both maps are finite coverings.
* `TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_heckeFst`,
  `TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_heckeFst_eq_degree`,
  `TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_heckeSnd`: their degrees.
* `TauCeti.AdelicPoints.LevelQuotient.finsum_heckeFst_heckeSnd`: the sum of `f ∘ p₂` over a fibre of
  `p₁`, as a sum over representatives of the left cosets in `UgV`. Both sums are `∑ᶠ`, which
  is `0` when infinitely many terms are nonzero.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–58.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, p. 13.
-/

public section

open IsDedekindDomain NumberField MulAction

namespace TauCeti.AdelicPoints.LevelQuotient

section General

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  (U V : Subgroup (FiniteAdelicPoints R K H)) (Kinf : Subgroup (InfinitePoints K H))
  (g : FiniteAdelicPoints R K H)

/-! ### The two maps -/

/-- **The first map of the Hecke correspondence** `T_g`: the level map `X_{U ∩ gVg⁻¹} → X_U`,
`[x] ↦ [x]`. -/
noncomputable def heckeFst :
    LevelQuotient (mackeySubgroup g V U) Kinf → LevelQuotient U Kinf :=
  levelMap mackeySubgroup_le_right le_rfl

/-- **The transpose of a Hecke correspondence**: the Hecke translation
`X_{U ∩ gVg⁻¹} ≃ₜ X_{V ∩ g⁻¹Ug}`, `[x] ↦ [x g]`. It exchanges the two maps of `T_g` with those of
`T_{g⁻¹}` (`TauCeti.AdelicPoints.LevelQuotient.heckeFst_heckeTranspose`,
`TauCeti.AdelicPoints.LevelQuotient.heckeSnd_heckeTranspose`). -/
noncomputable def heckeTranspose :
    LevelQuotient (mackeySubgroup g V U) Kinf ≃ₜ LevelQuotient (mackeySubgroup g⁻¹ U V) Kinf :=
  translate g fun _ ↦ mem_mackeySubgroup_iff_conj_mem

/-- **The second map of the Hecke correspondence** `T_g`: the map `X_{U ∩ gVg⁻¹} → X_V`,
`[x] ↦ [x g]`. It is the Hecke translation by `g` followed by a level map. -/
noncomputable def heckeSnd :
    LevelQuotient (mackeySubgroup g V U) Kinf → LevelQuotient V Kinf :=
  heckeFst V U Kinf g⁻¹ ∘ heckeTranspose U V Kinf g

/-- The first map of the Hecke correspondence is the level map. -/
theorem heckeFst_def : heckeFst U V Kinf g = levelMap mackeySubgroup_le_right le_rfl :=
  (rfl)

/-- The transpose is the Hecke translation by `g`. -/
theorem heckeTranspose_def :
    heckeTranspose U V Kinf g = translate g fun _ ↦ mem_mackeySubgroup_iff_conj_mem :=
  (rfl)

/-- The second map of the Hecke correspondence `T_g` is the transpose followed by the first map of
`T_{g⁻¹}`. -/
theorem heckeSnd_def :
    heckeSnd U V Kinf g = heckeFst V U Kinf g⁻¹ ∘ heckeTranspose U V Kinf g :=
  (rfl)

variable {U V Kinf g}

/-- The first map of `T_g` sends the class of `x` to the class of `x`. -/
@[simp]
theorem heckeFst_mk (x : AdelicPoints R K H) :
    heckeFst U V Kinf g (mk _ Kinf x) = mk U Kinf x :=
  levelMap_mk _ _ x

/-- The transpose sends the class of `x` to the class of `x g`. -/
@[simp]
theorem heckeTranspose_mk (x : AdelicPoints R K H) :
    heckeTranspose U V Kinf g (mk _ Kinf x) = mk _ Kinf (x * finiteEmbed R K H g) :=
  translate_mk _ _ x

/-- The inverse of the transpose sends the class of `x` to the class of `x g⁻¹`. -/
@[simp]
theorem heckeTranspose_symm_mk (x : AdelicPoints R K H) :
    (heckeTranspose U V Kinf g).symm (mk _ Kinf x) = mk _ Kinf (x * (finiteEmbed R K H g)⁻¹) :=
  translate_symm_mk _ _ x

/-- The second map of `T_g` sends the class of `x` to the class of `x g`. -/
@[simp]
theorem heckeSnd_mk (x : AdelicPoints R K H) :
    heckeSnd U V Kinf g (mk _ Kinf x) = mk V Kinf (x * finiteEmbed R K H g) := by
  rw [heckeSnd_def, Function.comp_apply, heckeTranspose_mk, heckeFst_mk]

/-- The first map of `T_{g⁻¹}` is the second map of `T_g`, after the transpose. -/
@[simp]
theorem heckeFst_heckeTranspose (p : LevelQuotient (mackeySubgroup g V U) Kinf) :
    heckeFst V U Kinf g⁻¹ (heckeTranspose U V Kinf g p) = heckeSnd U V Kinf g p :=
  (rfl)

/-- The second map of `T_{g⁻¹}` is the first map of `T_g`, after the transpose. -/
@[simp]
theorem heckeSnd_heckeTranspose (p : LevelQuotient (mackeySubgroup g V U) Kinf) :
    heckeSnd V U Kinf g⁻¹ (heckeTranspose U V Kinf g p) = heckeFst U V Kinf g p := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  simp [mul_assoc]

variable (U V Kinf g) in
/-- The first map of a Hecke correspondence is an open quotient map. -/
theorem isOpenQuotientMap_heckeFst : IsOpenQuotientMap (heckeFst U V Kinf g) :=
  isOpenQuotientMap_levelMap _ _

variable (U V Kinf g) in
/-- The second map of a Hecke correspondence is an open quotient map. -/
theorem isOpenQuotientMap_heckeSnd : IsOpenQuotientMap (heckeSnd U V Kinf g) :=
  (isOpenQuotientMap_heckeFst V U Kinf g⁻¹).comp (heckeTranspose U V Kinf g).isOpenQuotientMap

variable (U V Kinf g) in
/-- The first map of a Hecke correspondence is continuous. -/
@[fun_prop]
theorem continuous_heckeFst : Continuous (heckeFst U V Kinf g) :=
  (isOpenQuotientMap_heckeFst U V Kinf g).continuous

variable (U V Kinf g) in
/-- The second map of a Hecke correspondence is continuous. -/
@[fun_prop]
theorem continuous_heckeSnd : Continuous (heckeSnd U V Kinf g) :=
  (isOpenQuotientMap_heckeSnd U V Kinf g).continuous

/-- **The first map of a Hecke correspondence is proper** for a compact level `U`. -/
theorem isProperMap_heckeFst (hU : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (V : Subgroup (FiniteAdelicPoints R K H)) (Kinf : Subgroup (InfinitePoints K H))
    (g : FiniteAdelicPoints R K H) : IsProperMap (heckeFst U V Kinf g) :=
  isProperMap_levelMap _ hU Kinf

/-- **The second map of a Hecke correspondence is proper** for a compact level `V`. -/
theorem isProperMap_heckeSnd (hV : IsCompact (V : Set (FiniteAdelicPoints R K H)))
    (U : Subgroup (FiniteAdelicPoints R K H)) (Kinf : Subgroup (InfinitePoints K H))
    (g : FiniteAdelicPoints R K H) : IsProperMap (heckeSnd U V Kinf g) :=
  (isProperMap_heckeFst hV U Kinf g⁻¹).comp (heckeTranspose U V Kinf g).isProperMap

/-! ### Dependence on the double coset -/

/-- **The points related by a Hecke correspondence**: `T_g` relates the class of `x` in `X_U` to the
classes of `x h` in `X_V` for `h ∈ UgV`. -/
theorem exists_heckeFst_eq_and_heckeSnd_eq_iff {x : AdelicPoints R K H} {q : LevelQuotient V Kinf} :
    (∃ p, heckeFst U V Kinf g p = mk U Kinf x ∧ heckeSnd U V Kinf g p = q) ↔
      ∃ h ∈ DoubleCoset.doubleCoset g (U : Set (FiniteAdelicPoints R K H)) V,
        q = mk V Kinf (x * finiteEmbed R K H h) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (levelMap_eq_mk_iff _).1 (heckeFst_def U V Kinf g ▸ hp)
    exact ⟨u * g, DoubleCoset.mem_doubleCoset.2 ⟨u, hu, 1, V.one_mem, by simp⟩,
      by simp [mul_assoc]⟩
  · rintro ⟨_, hh, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hh
    refine ⟨mk _ Kinf (x * finiteEmbed R K H u), ?_, ?_⟩
    · rw [heckeFst_mk, mk_mul_finiteEmbed_of_mem hu]
    · rw [heckeSnd_mk, map_mul, map_mul, ← mul_assoc, ← mul_assoc, mk_mul_finiteEmbed_of_mem hv]

/-- **Changing the representative of the double coset**: for `u ∈ U` and `v ∈ V`, the homeomorphism
`X_{U ∩ (ugv)V(ugv)⁻¹} ≃ₜ X_{U ∩ gVg⁻¹}`, `[x] ↦ [x u]`. It commutes with the maps of `T_{ugv}` and
`T_g` to `X_U` and `X_V`. -/
noncomputable def heckeCongr {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V) :
    LevelQuotient (mackeySubgroup (u * g * v) V U) Kinf ≃ₜ
      LevelQuotient (mackeySubgroup g V U) Kinf :=
  translate u fun _ ↦ mem_mackeySubgroup_mul_mul_iff hu hv

/-- Changing the representative by `u` and `v` is the Hecke translation by `u`. -/
theorem heckeCongr_def {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V) :
    heckeCongr (Kinf := Kinf) (g := g) hu hv =
      translate u fun _ ↦ mem_mackeySubgroup_mul_mul_iff hu hv :=
  (rfl)

/-- Changing the representative by `u` and `v` sends the class of `x` to the class of `x u`. -/
@[simp]
theorem heckeCongr_mk {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V)
    (x : AdelicPoints R K H) :
    heckeCongr (Kinf := Kinf) (g := g) hu hv (mk _ Kinf x) =
      mk _ Kinf (x * finiteEmbed R K H u) :=
  translate_mk _ _ x

/-- The inverse of the change of representative by `u` and `v` sends the class of `x` to the class
of `x u⁻¹`. -/
@[simp]
theorem heckeCongr_symm_mk {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V)
    (x : AdelicPoints R K H) :
    (heckeCongr (Kinf := Kinf) (g := g) hu hv).symm (mk _ Kinf x) =
      mk _ Kinf (x * (finiteEmbed R K H u)⁻¹) :=
  translate_symm_mk _ _ x

/-- Changing the representative is compatible with the maps to `X_U`. -/
@[simp]
theorem heckeFst_heckeCongr {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V)
    (p : LevelQuotient (mackeySubgroup (u * g * v) V U) Kinf) :
    heckeFst U V Kinf g (heckeCongr hu hv p) = heckeFst U V Kinf (u * g * v) p := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  rw [heckeCongr_mk, heckeFst_mk, heckeFst_mk, mk_mul_finiteEmbed_of_mem hu]

/-- Changing the representative is compatible with the maps to `X_V`. -/
@[simp]
theorem heckeSnd_heckeCongr {u v : FiniteAdelicPoints R K H} (hu : u ∈ U) (hv : v ∈ V)
    (p : LevelQuotient (mackeySubgroup (u * g * v) V U) Kinf) :
    heckeSnd U V Kinf g (heckeCongr hu hv p) = heckeSnd U V Kinf (u * g * v) p := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  rw [heckeCongr_mk, heckeSnd_mk, heckeSnd_mk, map_mul, map_mul, ← mul_assoc, ← mul_assoc,
    mk_mul_finiteEmbed_of_mem hv]

variable (Kinf) in
/-- **The Hecke correspondence depends only on the double coset** `UgV`: if `g' ∈ UgV`, there is a
homeomorphism between the sources of `T_{g'}` and `T_g` which commutes with the maps to `X_U` and
`X_V`. -/
theorem exists_homeomorph_heckeFst_comp_eq_and_heckeSnd_comp_eq_of_mem_doubleCoset
    {g' : FiniteAdelicPoints R K H}
    (hg' : g' ∈ DoubleCoset.doubleCoset g (U : Set (FiniteAdelicPoints R K H)) V) :
    ∃ e : LevelQuotient (mackeySubgroup g' V U) Kinf ≃ₜ LevelQuotient (mackeySubgroup g V U) Kinf,
      heckeFst U V Kinf g ∘ e = heckeFst U V Kinf g' ∧
        heckeSnd U V Kinf g ∘ e = heckeSnd U V Kinf g' := by
  obtain ⟨u, hu, v, hv, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hg'
  exact ⟨heckeCongr hu hv, funext (heckeFst_heckeCongr hu hv), funext (heckeSnd_heckeCongr hu hv)⟩

/-! ### Translations as Hecke correspondences -/

/-- If `g⁻¹Ug ≤ V`, the first map of `T_g` is a homeomorphism. -/
theorem isHomeomorph_heckeFst (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) :
    IsHomeomorph (heckeFst U V Kinf g) := by
  have h : U ≤ mackeySubgroup g V U := fun u hu ↦ mem_mackeySubgroup_iff.2 ⟨hu, hg u hu⟩
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨(isOpenQuotientMap_heckeFst U V Kinf g).isQuotientMap,
      Function.LeftInverse.injective (g := levelMap h le_rfl) fun p ↦ ?_⟩
  rw [heckeFst_def, levelMap_levelMap, levelMap_refl]

/-- If `U = gVg⁻¹`, given on elements, the correspondence `T_g` is the graph of the Hecke
translation `X_U ≃ₜ X_V`, `[x] ↦ [x g]`: its second map is that translation after its first map,
which is a homeomorphism by `TauCeti.AdelicPoints.LevelQuotient.isHomeomorph_heckeFst`. -/
theorem heckeSnd_eq_translate_heckeFst (hg : ∀ u, u ∈ U ↔ g⁻¹ * u * g ∈ V)
    (p : LevelQuotient (mackeySubgroup g V U) Kinf) :
    heckeSnd U V Kinf g p = translate g hg (heckeFst U V Kinf g p) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  simp

/-- For `g ∈ U` the two maps of the correspondence `T_g` from `X_U` to itself agree. As the first
one is a homeomorphism, `T_g` is the graph of the identity; this includes `g = 1`. -/
theorem heckeSnd_eq_heckeFst_of_mem (hg : g ∈ U) : heckeSnd U U Kinf g = heckeFst U U Kinf g := by
  ext p
  obtain ⟨x, rfl⟩ := mk_surjective _ _ p
  rw [heckeSnd_mk, heckeFst_mk, mk_mul_finiteEmbed_of_mem hg]

variable (U Kinf g) in
/-- **Following a Hecke correspondence by a translation**: for `V' = zVz⁻¹`, given on elements, the
correspondence `T_{gz}` from `X_U` to `X_V` is the correspondence `T_g` from `X_U` to `X_{V'}`
followed by the Hecke translation `X_{V'} ≃ₜ X_V` by `z`. If `z` is central, then `V' = V`. -/
theorem exists_homeomorph_heckeFst_comp_eq_and_translate_comp_heckeSnd_comp_eq
    {V' : Subgroup (FiniteAdelicPoints R K H)} {z : FiniteAdelicPoints R K H}
    (hz : ∀ v, v ∈ V' ↔ z⁻¹ * v * z ∈ V) :
    ∃ e : LevelQuotient (mackeySubgroup (g * z) V U) Kinf ≃ₜ
        LevelQuotient (mackeySubgroup g V' U) Kinf,
      heckeFst U V' Kinf g ∘ e = heckeFst U V Kinf (g * z) ∧
        translate z hz ∘ heckeSnd U V' Kinf g ∘ e = heckeSnd U V Kinf (g * z) := by
  -- The two levels are equal, so `e` is the translation by `1`.
  refine ⟨translate 1 fun u ↦ by simp [hz, mul_assoc], ?_, ?_⟩ <;> ext p <;>
    obtain ⟨x, rfl⟩ := mk_surjective _ _ p <;> simp [mul_assoc]

end General

/-! ### Hecke correspondences at a neat level -/

section TorsionFree

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.FiniteType K H]
  {U V : Subgroup (FiniteAdelicPoints (𝓞 K) K H)} {Kinf : Subgroup (InfinitePoints K H)}

/-- **The first map of a Hecke correspondence is a finite covering.** Let `U` be compact and `V`
open, such that the arithmetic groups `Γ_{x,U}` are torsion free, for instance with `U` neat
(`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`). Let `K_∞` be closed, with `K_∞ ∩ G(𝔸_K)^1`
compact, and such that `K_∞` and `G(𝔸_K)^1` generate `G(𝔸_K)`. Then `X_{U ∩ gVg⁻¹} → X_U` is a
finite covering map. Its degree is computed in
`TauCeti.AdelicPoints.LevelQuotient.natCard_preimage_heckeFst`. -/
theorem isFiniteCover_heckeFst (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hV : IsOpen (V : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) (g : FiniteAdelicPoints (𝓞 K) K H) :
    IsFiniteCover (heckeFst U V Kinf g) :=
  isFiniteCover_levelMap htf _ hU (V.isOpen_mackeySubgroup_subgroupOf U hV g) hKc hK hKH

/-- **The second map of a Hecke correspondence is a finite covering**, under the conditions of
`TauCeti.AdelicPoints.LevelQuotient.isFiniteCover_heckeFst` with `U` and `V` exchanged. -/
theorem isFiniteCover_heckeSnd (htf : ∀ x, IsMulTorsionFree (levelArithmetic x V))
    (hV : IsCompact (V : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hKc : IsClosed (Kinf : Set (InfinitePoints K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H)))
    (hKH : levelSubgroup ⊥ Kinf ⊔ normOne K H = ⊤) (g : FiniteAdelicPoints (𝓞 K) K H) :
    IsFiniteCover (heckeSnd U V Kinf g) :=
  (isFiniteCover_heckeFst htf hV hU hKc hK hKH g⁻¹).comp
    (heckeTranspose U V Kinf g).isFiniteCover

/-- **The degree of a Hecke correspondence.** If the arithmetic groups `Γ_{x,U}` are torsion free
and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, every fibre of the first map of `T_g` has
`[U : U ∩ gVg⁻¹]` points. If the index is infinite, both sides are `0`. -/
theorem natCard_preimage_heckeFst (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (g : FiniteAdelicPoints (𝓞 K) K H)
    (q : LevelQuotient U Kinf) :
    Nat.card (heckeFst U V Kinf g ⁻¹' {q}) = (mackeySubgroup g V U).relIndex U :=
  natCard_preimage_levelMap htf _ hU hK q

/-- **The degree of a Hecke correspondence is the degree of its double coset** `UgV`, the number of
left cosets of `V` in `UgV`. If there are infinitely many, both sides are `0`. -/
theorem natCard_preimage_heckeFst_eq_degree
    (htf : ∀ x, IsMulTorsionFree (levelArithmetic x U))
    (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (g : FiniteAdelicPoints (𝓞 K) K H)
    (q : LevelQuotient U Kinf) :
    Nat.card (heckeFst U V Kinf g ⁻¹' {q}) =
      (HeckeCoset.mk U V (⟨g, Submonoid.mem_top g⟩ : (⊤ : Submonoid _))).degree := by
  rw [natCard_preimage_heckeFst htf hU hK, HeckeCoset.degree_mk, mackeySubgroup_def,
    Subgroup.inf_relIndex_left, Subgroup.toConjAct_smul_eq_mulAut_conj_smul]

section Fiber

variable (x : AdelicPoints (𝓞 K) K H)
  (htf : IsMulTorsionFree (levelArithmetic (finiteProjection (𝓞 K) K H x) U))
  (hU : IsCompact (U : Set (FiniteAdelicPoints (𝓞 K) K H)))
  (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
    Set (AdelicPoints (𝓞 K) K H)))
  (g : FiniteAdelicPoints (𝓞 K) K H)

include htf hU hK

/-- **The fibre of the first map of a Hecke correspondence.** If the arithmetic group `Γ_{x_f,U}`
is torsion free and `U` and `K_∞ ∩ G(𝔸_K)^1` are compact, the fibre of `p₁` over `[x]` is in
bijection with the left cosets of `V` in `UgV`, the `U`-orbit of `gV`. The coset `ugV` corresponds
to `[x u]`; the second map of `T_g` sends the point of `hV` to `[x h]`
(`TauCeti.AdelicPoints.LevelQuotient.heckeSnd_heckeFiberEquiv`). -/
noncomputable def heckeFiberEquiv :
    orbit U (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V) ≃ heckeFst U V Kinf g ⁻¹' {mk U Kinf x} :=
  calc
    _ ≃ U ⧸ (mackeySubgroup g V U).subgroupOf U :=
      (orbitEquivQuotientStabilizer U _).trans
        (Subgroup.quotientEquivOfEq (stabilizer_eq_mackeySubgroup_subgroupOf g V U))
    _ ≃ levelMap mackeySubgroup_le_right le_rfl ⁻¹' {mk U Kinf x} :=
      quotientEquivPreimageLevelMap x htf _ hU hK
    _ ≃ heckeFst U V Kinf g ⁻¹' {mk U Kinf x} :=
      Set.equivOfEq (congrArg (· ⁻¹' {mk U Kinf x}) (heckeFst_def U V Kinf g).symm)

/-- The coset `ugV` corresponds to the point `[x u]` of the fibre over `[x]`. -/
@[simp]
theorem coe_heckeFiberEquiv_smul (u : U) :
    (heckeFiberEquiv x htf hU hK g ⟨u • (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V),
      mem_orbit _ u⟩ : LevelQuotient (mackeySubgroup g V U) Kinf) =
      mk _ Kinf (x * finiteEmbed (𝓞 K) K H u) := by
  have h : orbitEquivQuotientStabilizer U (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V)
      ⟨u • (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V), mem_orbit _ u⟩ = u :=
    (Equiv.eq_symm_apply _).1 (Subtype.ext (by simp))
  simp [heckeFiberEquiv, Trans.trans, h]

/-- **The second map on a fibre of the first**: it sends the point of the fibre over `[x]` given by
the coset `hV ⊆ UgV` to `[x h]`. -/
@[simp]
theorem heckeSnd_heckeFiberEquiv {h : FiniteAdelicPoints (𝓞 K) K H}
    (hh : (h : FiniteAdelicPoints (𝓞 K) K H ⧸ V) ∈ orbit U (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V)) :
    heckeSnd U V Kinf g (heckeFiberEquiv (V := V) x htf hU hK g ⟨h, hh⟩ :
      LevelQuotient (mackeySubgroup g V U) Kinf) =
      mk V Kinf (x * finiteEmbed (𝓞 K) K H h) := by
  obtain ⟨u, hu⟩ := mem_orbit_iff.1 hh
  -- `U` acts on `G(𝔸_f)/V` by multiplication of representatives, so `u g V = h V`.
  have hv : (u * g)⁻¹ * h ∈ V := by
    rw [← QuotientGroup.eq, ← hu, Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul]
  have hp : (⟨h, hh⟩ : orbit U (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V)) = ⟨u • g, mem_orbit _ u⟩ :=
    Subtype.ext hu.symm
  rw [hp, coe_heckeFiberEquiv_smul, heckeSnd_mk, mul_assoc, ← map_mul,
    ← mk_mul_finiteEmbed_of_mem hv, mul_assoc, ← map_mul, mul_inv_cancel_left]

/-- **A Hecke correspondence acts by the double coset.** Let the arithmetic group `Γ_{x_f,U}` be
torsion free and `U` and `K_∞ ∩ G(𝔸_K)^1` compact, and let `UgV` be the disjoint union of the left
cosets `a i V`. Then pulling back a function `f` on `X_V` along `p₂` and summing over the fibre of
`p₁` at `[x]` gives `∑ᶠ i, f [x (a i)]`. If there are finitely many cosets, for instance for `V`
open, these are ordinary finite sums. In general both sides are `0` when infinitely many terms are
nonzero. -/
theorem finsum_heckeFst_heckeSnd {ι M : Type*} [AddCommMonoid M]
    {a : ι → FiniteAdelicPoints (𝓞 K) K H} (ha : U.IsCosetSystem V g a)
    (f : LevelQuotient V Kinf → M) :
    ∑ᶠ p : heckeFst U V Kinf g ⁻¹' {mk U Kinf x}, f (heckeSnd U V Kinf g p) =
      ∑ᶠ i, f (mk V Kinf (x * finiteEmbed (𝓞 K) K H (a i))) := by
  have himage : QuotientGroup.mk '' DoubleCoset.doubleCoset g (U : Set _) V =
      orbit U (g : FiniteAdelicPoints (𝓞 K) K H ⧸ V) := by
    rw [← preimage_orbit_eq_doubleCoset, Set.image_preimage_eq _ QuotientGroup.mk_surjective]
  let e := ha.equivCosets.trans (Set.equivOfEq himage)
  have he (i : ι) : (e i : FiniteAdelicPoints (𝓞 K) K H ⧸ V) = a i := by simp [e]
  rw [← finsum_comp_equiv (e.trans (heckeFiberEquiv x htf hU hK g))]
  refine finsum_congr fun i ↦ ?_
  have hi : e i = ⟨a i, he i ▸ (e i).property⟩ := Subtype.ext (he i)
  rw [Equiv.trans_apply, hi, heckeSnd_heckeFiberEquiv]

end Fiber

/-- **The degree of the second map of a Hecke correspondence.** If the arithmetic groups `Γ_{x,V}`
are torsion free and `V` and `K_∞ ∩ G(𝔸_K)^1` are compact, every fibre of the second map of `T_g`
has `[V : V ∩ g⁻¹Ug]` points. If the index is infinite, both sides are `0`. -/
theorem natCard_preimage_heckeSnd (htf : ∀ x, IsMulTorsionFree (levelArithmetic x V))
    (hV : IsCompact (V : Set (FiniteAdelicPoints (𝓞 K) K H)))
    (hK : IsCompact ((levelSubgroup ⊥ Kinf ⊓ normOne K H : Subgroup (AdelicPoints (𝓞 K) K H)) :
      Set (AdelicPoints (𝓞 K) K H))) (g : FiniteAdelicPoints (𝓞 K) K H)
    (q : LevelQuotient V Kinf) :
    Nat.card (heckeSnd U V Kinf g ⁻¹' {q}) = (mackeySubgroup g⁻¹ U V).relIndex V := by
  rw [← natCard_preimage_heckeFst htf hV hK g⁻¹ q, heckeSnd_def, Set.preimage_comp]
  exact Nat.card_preimage_of_injective (heckeTranspose U V Kinf g).injective
    (by simp [(heckeTranspose U V Kinf g).surjective.range_eq])

end TorsionFree

end TauCeti.AdelicPoints.LevelQuotient
