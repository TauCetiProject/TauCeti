/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Power
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections

/-!
# The group scheme `μ_N` of roots of unity over a base

For a scheme `S` and an integer `N ≥ 1`, the group scheme `μ_{N,S}` of `N`-th roots of unity is the
diagonalizable group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`
(`TauCeti.GroupScheme.mu`). For `a ∈ ℤ/Nℤ` the power map `[a] : ζ ↦ ζ^a` is the homomorphism
induced by multiplication by `a` on the character group `ℤ/Nℤ` (`TauCeti.GroupScheme.muPow`);
`[1]` is the identity and `[ab] = [a] ≫ [b]`, so `[a]` is an automorphism when `a` is a unit.
For `d ∣ N`, the reduction `ℤ/Nℤ → ℤ/dℤ` induces the inclusion `μ_d ⟶ μ_N`
(`TauCeti.GroupScheme.muInclusion`); these inclusions compose and commute with base change.

A morphism `f : S' ⟶ S` induces the morphism `μ_{N,S'} ⟶ μ_{N,S}`, which exhibits `μ_{N,S'}` as
the base change of `μ_{N,S}`: it is the case `M = ℤ/Nℤ` of
`TauCeti.GroupScheme.diagonalizableBaseChangeMap`. It commutes with the power maps, by
`TauCeti.GroupScheme.diagonalizableMap_left_diagonalizableBaseChangeMap` and `muPow_def`. Sections
of `μ_{N,S}` have a base change to sections of `μ_{N,S'}`
(`TauCeti.GroupScheme.muSectionPullback`).

Over every base, the points of `μ_N` are killed by `N` (`TauCeti.GroupScheme.mu_pow_eq_one`), so
are the homomorphisms out of `μ_N` (`TauCeti.GroupScheme.mu_hom_pow_eq_one`), and the power map
`[a]` carries a point `x` to `x ^ a` (`TauCeti.GroupScheme.comp_muPow`,
`TauCeti.GroupScheme.comp_muPow_of_intCast_eq`).

## Main declarations

* `TauCeti.GroupScheme.mu S N`: the group scheme `μ_{N,S}`.
* `TauCeti.GroupScheme.muPow S N a`: the power map `[a]` of `μ_{N,S}`, with `muPow_def`,
  `muPow_one`, `muPow_mul` and, for a unit `a`, the automorphism `muPowIso` (`muPowIso_hom`,
  `muPowIso_inv`).
* `TauCeti.GroupScheme.muInclusion S h`: the inclusion `μ_d ⟶ μ_N` for `h : d ∣ N`, with
  `muInclusion_def`, `muInclusion_self`, `muInclusion_comp_muInclusion` and the base-change
  compatibility `mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom`.
* `TauCeti.GroupScheme.muSectionPullback N f`: base change of sections of `μ_N` along `f`.
* `TauCeti.GroupScheme.muTautologicalSection S N`: the section of `μ_N` over the scheme `μ_N` given
  by the diagonal, of which every section of a base change of `μ_N` is a base change
  (`TauCeti.GroupScheme.eq_muSectionPullback_muTautologicalSection_iff`).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The group scheme `μ_{N,S}` of `N`-th roots of unity** over a scheme `S`: the diagonalizable
group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`. -/
noncomputable abbrev mu : Grp (Over S) :=
  diagonalizable S (ULift.{u} (ZMod N))

/-- **The power map `[a] : ζ ↦ ζ^a`** of `μ_{N,S}`, for `a ∈ ℤ/Nℤ`: the homomorphism induced by
multiplication by `a` on the character group `ℤ/Nℤ`. -/
noncomputable def muPow (a : ZMod N) : mu S N ⟶ mu S N :=
  diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a))

/-- The power map `[a]` is `diagonalizableMap` of multiplication by `a` on `ℤ/Nℤ`. -/
theorem muPow_def (a : ZMod N) :
    muPow S N a = diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a)) :=
  (rfl)

/-- The power map `[1]` is the identity. -/
@[simp]
theorem muPow_one : muPow S N 1 = 𝟙 _ := by
  have : AddMonoidHom.mulLeft (ULift.up (1 : ZMod N)) = AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp)
  rw [muPow, this, diagonalizableMap_id]

/-- The power maps compose by multiplying exponents: `[ab] = [a] ≫ [b]`. -/
theorem muPow_mul (a b : ZMod N) : muPow S N (a * b) = muPow S N a ≫ muPow S N b := by
  have : AddMonoidHom.mulLeft (ULift.up (a * b)) =
      (AddMonoidHom.mulLeft (ULift.up a)).comp (AddMonoidHom.mulLeft (ULift.up.{u} b)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp [mul_assoc])
  rw [muPow, this, diagonalizableMap_comp, muPow, muPow]

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an automorphism of `μ_{N,S}`, with inverse
`[a⁻¹]`. -/
noncomputable def muPowIso (a : (ZMod N)ˣ) : mu S N ≅ mu S N where
  hom := muPow S N a
  inv := muPow S N ↑a⁻¹
  hom_inv_id := by rw [← muPow_mul, Units.mul_inv, muPow_one]
  inv_hom_id := by rw [← muPow_mul, Units.inv_mul, muPow_one]

/-- The automorphism `muPowIso S N a` is the power map `[a]`. -/
@[simp]
theorem muPowIso_hom (a : (ZMod N)ˣ) : (muPowIso S N a).hom = muPow S N a :=
  (rfl)

/-- The inverse of the automorphism `muPowIso S N a` is the power map `[a⁻¹]`. -/
@[simp]
theorem muPowIso_inv (a : (ZMod N)ˣ) : (muPowIso S N a).inv = muPow S N ↑a⁻¹ :=
  (rfl)

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an isomorphism of schemes. -/
instance isIso_muPow_left (a : (ZMod N)ˣ) : IsIso (muPow S N a).hom.hom.left :=
  inferInstanceAs <| IsIso ((Grp.forget _ ⋙ Over.forget _).map (muPowIso S N a).hom)

/-! ### Inclusions `μ_d ⟶ μ_N` -/

/-- **The inclusion `μ_d ⟶ μ_N`** for `d ∣ N`: the homomorphism induced by the reduction
`ℤ/Nℤ → ℤ/dℤ` on character groups (`muInclusion_def`). -/
noncomputable def muInclusion {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) : mu S d ⟶ mu S N :=
  diagonalizableMap S (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

/-- The inclusion `μ_d ⟶ μ_N` is `diagonalizableMap` of the reduction `ℤ/Nℤ → ℤ/dℤ`. -/
theorem muInclusion_def {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    muInclusion S h = diagonalizableMap S (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)) :=
  (rfl)

/-- The inclusion `μ_N ⟶ μ_N` is the identity. -/
@[simp]
theorem muInclusion_self : muInclusion S (dvd_refl N) = 𝟙 _ := by
  have : AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((ZMod.castHom (dvd_refl N) (ZMod N)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom) =
      AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp)
  rw [muInclusion_def, this, diagonalizableMap_id]

/-- The inclusions compose: `μ_d ⟶ μ_e ⟶ μ_N` is the inclusion `μ_d ⟶ μ_N`. -/
@[reassoc (attr := simp)]
theorem muInclusion_comp_muInclusion {d e N : ℕ} [NeZero d] [NeZero e] [NeZero N] (h : d ∣ e)
    (h' : e ∣ N) : muInclusion S h ≫ muInclusion S h' = muInclusion S (h.trans h') := by
  have : AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((ZMod.castHom (h.trans h') (ZMod d)).toAddMonoidHom.comp
        (AddEquiv.ulift : ULift.{u} (ZMod N) ≃+ ZMod N).toAddMonoidHom) =
      (AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((ZMod.castHom h (ZMod d)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)).comp
      (AddEquiv.ulift.symm.toAddMonoidHom.comp
        ((ZMod.castHom h' (ZMod e)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by
      rw [← ZMod.castHom_comp h h']
      simp [-ZMod.castHom_comp])
  rw [muInclusion_def, muInclusion_def, muInclusion_def, this, diagonalizableMap_comp]

/-- The inclusions `μ_d ⟶ μ_N` commute with base change along `f : S' ⟶ S`. -/
@[reassoc]
theorem mapGrp_map_muInclusion_comp_diagonalizableBaseChangeIso_hom {S' : Scheme.{u}}
    (f : S' ⟶ S) {d N : ℕ} [NeZero d] [NeZero N] (h : d ∣ N) :
    (Over.pullback f).mapGrp.map (muInclusion S h) ≫
        (diagonalizableBaseChangeIso (ULift.{u} (ZMod N)) f).hom =
      (diagonalizableBaseChangeIso (ULift.{u} (ZMod d)) f).hom ≫ muInclusion S' h :=
  diagonalizableBaseChangeIso_hom_naturality f _

/-- Precomposing a closed immersion from `μ_N` with a unit power preserves closed immersions. -/
instance isClosedImmersion_muPow_comp_left (a : (ZMod N)ˣ) {H : Over S}
    (α : (mu S N).X ⟶ H) [IsClosedImmersion α.left] :
    IsClosedImmersion ((muPow S N a).hom.hom ≫ α).left := by
  rw [Over.comp_left]
  infer_instance

section Points

variable {S S' S'' : Scheme.{u}} {N : ℕ} [NeZero N]

/-! ### Powers of points -/

/-- Every point of `μ_N` is killed by `N`, over every base. -/
@[simp]
theorem mu_pow_eq_one {T : Over S} (x : T ⟶ (mu S N).X) : x ^ N = 1 :=
  diagonalizable_pow_eq_one_of_nsmul_eq_zero (fun m ↦ ULift.ext (by simp)) x

/-- The image of a point of `μ_N` under a homomorphism is killed by `N`. -/
@[simp]
theorem mu_comp_pow_eq_one {T H : Over S} [MonObj H] (x : T ⟶ (mu S N).X) (f : (mu S N).X ⟶ H)
    [IsMonHom f] : (x ≫ f) ^ N = 1 := by
  rw [← MonObj.pow_comp, mu_pow_eq_one, MonObj.one_comp]

/-- A homomorphism out of `μ_N` is killed by `N`. -/
@[simp]
theorem mu_hom_pow_eq_one {H : Over S} [MonObj H] (f : (mu S N).X ⟶ H) [IsMonHom f] :
    f ^ N = 1 := by
  simpa using mu_comp_pow_eq_one (𝟙 _) f

/-- The power map `[a]` of `μ_N` carries a point `x` to `x ^ a`. This is not a `simp` lemma: it
would rewrite a composite `[a] ≫ [b]` of power maps as a power of `[a]`, against `muPow_mul`. -/
theorem comp_muPow {T : Over S} (x : T ⟶ (mu S N).X) (a : ZMod N) :
    x ≫ (muPow S N a).hom.hom = x ^ a.val := by
  have h : AddMonoidHom.mulLeft (ULift.up a) = a.val • AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun m ↦ ULift.ext <| by
      simp only [AddMonoidHom.coe_mulLeft, ULift.mul_down, AddMonoidHom.smul_apply,
        AddMonoidHom.id_apply, ULift.smul_down]
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [muPow_def, h, comp_diagonalizableMap_nsmul_id]

/-- The power map `[a]` of `μ_N` carries a point `x` to `x ^ n` for every integer `n` in the
class `a`. -/
theorem comp_muPow_of_intCast_eq {T : Over S} (x : T ⟶ (mu S N).X) {a : ZMod N} {n : ℤ}
    (hn : (n : ZMod N) = a) : x ≫ (muPow S N a).hom.hom = x ^ n := by
  rw [comp_muPow, ← hn, ← zpow_natCast, ← ZMod.cast_eq_val, ZMod.coe_intCast,
    zpow_eq_zpow_emod' n (mu_pow_eq_one x)]

/-! ### Base change of sections -/

/-- **Base change of sections of `μ_N`** along `f : S' ⟶ S`, as a homomorphism of groups. -/
noncomputable def muSectionPullback (N : ℕ) [NeZero N] (f : S' ⟶ S) :
    (𝟙_ (Over S) ⟶ (mu S N).X) →* (𝟙_ (Over S') ⟶ (mu S' N).X) :=
  Over.sectionsPullback (isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f)
    (mul_left_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f)

/-- The base change of `ζ` along `f`, followed by `μ_{N,S'} ⟶ μ_{N,S}`, is `f` followed by `ζ`. -/
@[reassoc (attr := simp)]
theorem muSectionPullback_left_comp (f : S' ⟶ S) (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    (muSectionPullback N f ζ).left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f =
      f ≫ ζ.left :=
  Over.sectionsPullback_left_comp _ _ ζ

/-- The base change of `ζ` along `f` is the only section of `μ_{N,S'}` whose composite with
`μ_{N,S'} ⟶ μ_{N,S}` is `f` followed by `ζ`. -/
theorem eq_muSectionPullback_iff (f : S' ⟶ S) {ζ : 𝟙_ (Over S) ⟶ (mu S N).X}
    {ξ : 𝟙_ (Over S') ⟶ (mu S' N).X} :
    ξ = muSectionPullback N f ζ ↔
      ξ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = f ≫ ζ.left :=
  Over.eq_sectionsPullback_iff _ _

/-- Base change of sections of `μ_N` along the identity is the identity. -/
@[simp]
theorem muSectionPullback_id (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) : muSectionPullback N (𝟙 S) ζ = ζ := by
  simp only [muSectionPullback, diagonalizableBaseChangeMap_id, Over.sectionsPullback_id]

/-- Base change of sections of `μ_N` along a composite is iterated base change. -/
theorem muSectionPullback_comp (f : S' ⟶ S) (f' : S'' ⟶ S') (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    muSectionPullback N (f' ≫ f) ζ = muSectionPullback N f' (muSectionPullback N f ζ) := by
  simp only [muSectionPullback, diagonalizableBaseChangeMap_comp]
  exact Over.sectionsPullback_comp _ _ _ _ ζ

/-- The pullbacks of a section `ζ` of `μ_N` over `K` to `K`-algebras are compatible with
homomorphisms of `K`-algebras. -/
theorem muSectionPullback_algebraMap {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (ζ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X) (φ : A →ₐ[K] B) :
    muSectionPullback N (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
        (muSectionPullback N (Spec.map (CommRingCat.ofHom (algebraMap K A))) ζ) =
      muSectionPullback N (Spec.map (CommRingCat.ofHom (algebraMap K B))) ζ := by
  rw [← muSectionPullback_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, φ.comp_algebraMap]

variable (S N) in
/-- The **tautological section** of `μ_N` over the scheme `μ_N` itself: the section of
`μ_N ×_S μ_N` over `μ_N` given by the diagonal. Every section of a base change of `μ_N` is a base
change of it (`eq_muSectionPullback_muTautologicalSection_iff`). -/
noncomputable def muTautologicalSection :
    𝟙_ (Over (mu S N).X.left) ⟶ (mu (mu S N).X.left N).X :=
  -- the underlying scheme of `𝟙_ (Over (mu S N).X.left)` is `(mu S N).X.left` by definition
  Over.homMk ((isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (mu S N).X.hom).lift
    (𝟙 _) (𝟙 _) (by simp)) (IsPullback.lift_snd _ _ _ _)

/-- The tautological section, followed by the projection to `μ_N`, is the identity. -/
@[reassoc (attr := simp)]
theorem muTautologicalSection_left_comp :
    (muTautologicalSection S N).left ≫
      diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (mu S N).X.hom = 𝟙 (mu S N).X.left :=
  IsPullback.lift_fst _ _ _ _

/-- **The universal property of the tautological section.** For a point `z` of `μ_N` with values in
`S'`, the base change of the tautological section along `z` is the only section of `μ_{N,S'}` whose
composite with the projection to `μ_N` is `z`. -/
theorem eq_muSectionPullback_muTautologicalSection_iff (z : S' ⟶ (mu S N).X.left)
    {ζ : 𝟙_ (Over S') ⟶ (mu S' N).X} :
    ζ = muSectionPullback N z (muTautologicalSection S N) ↔
      ζ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (z ≫ (mu S N).X.hom) = z := by
  have h : (muSectionPullback N z (muTautologicalSection S N)).left ≫
      diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (z ≫ (mu S N).X.hom) = z := by
    rw [diagonalizableBaseChangeMap_comp, muSectionPullback_left_comp_assoc,
      muTautologicalSection_left_comp, Category.comp_id]
  exact ⟨fun hζ ↦ hζ ▸ h, fun hζ ↦ Over.hom_ext_of_isPullback
    (isPullback_diagonalizableBaseChangeMap _ (z ≫ (mu S N).X.hom)) (hζ.trans h.symm)⟩

end Points

end TauCeti.GroupScheme
