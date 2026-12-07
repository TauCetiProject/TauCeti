/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact

/-!
# The determinant of an extension of vector bundles

Let `0 → E → M → G → 0` be a short exact sequence of `𝒪_X`-modules on a scheme `X` whose end terms
`E` and `G` are finite locally free of constant ranks `n` and `r`. Then the top exterior powers
satisfy

`⋀ⁿ E ⊗ ⋀ʳ G ≅ ⋀ⁿ⁺ʳ M`,

through the isomorphism sending `(e₁ ∧ ⋯ ∧ eₙ) ⊗ (g₁ ∧ ⋯ ∧ gᵣ)` to `e₁ ∧ ⋯ ∧ eₙ ∧ z₁ ∧ ⋯ ∧ zᵣ`
for any local lifts `zⱼ` of the `gⱼ` to `M`; the subsheaf factor comes first. This holds on every
open of `X`. The middle term `M` is itself finite locally free of constant rank `n + r`, and
`FixedRank.ofShortExact` bundles it as a vector bundle `F` of that rank. The comparison gives an
isomorphism `det E ⊗ det G ≅ det F` of invertible sheaves, and the class of `det F` in the Picard
group is the product of the classes of `det E` and `det G`.

The isomorphism is glued from the determinant comparison
`TauCeti.exteriorPower.shortExactEquivOfBasis` of short exact sequences of finite free modules,
applied to the sections over the affine opens on which `E` and `G` are free (their frames): the
sections functor over an affine open is exact on quasi-coherent modules, and the wedge formula
makes the local comparisons compatible with restriction.

The comparison is natural for morphisms of short exact sequences, and it is associative for a
filtration `A ⊆ B ⊆ C` with finite locally free subquotients: the two identifications of
`⋀ᵃ A ⊗ ⋀ᵖ (B / A) ⊗ ⋀^q (C / B)` with `⋀ᵃ⁺ᵖ⁺q C` agree. Both are checked on wedges of sections
over affine opens, which determine morphisms out of tensor products of exterior powers of finite
locally free sheaves (`exteriorPower_tensor_hom_ext`).

## Main declarations

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso`: the isomorphism
  `⋀ⁿ E ⊗ ⋀ʳ G ≅ ⋀ⁿ⁺ʳ M` of `𝒪_X`-modules, characterized by its value on wedges
  (`exteriorPowerShortExactIso_hom_app`, `eq_exteriorPowerShortExactIso_hom`);
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_naturality` and
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_assoc`: its
  naturality and its associativity for filtrations;
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinantShortExactIso`: the isomorphism
  `det E ⊗ det G ≅ det F` of invertible sheaves for a vector bundle `F` of rank `n + r`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_determinant_obj_of_shortExact`: the class of
  `det F` in the Picard group is the product of the classes of `det E` and `det G`.

The construction of the comparison is adapted from
`QPainleve.AlgebraicGeometry.VectorBundle.Determinant` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0). Its naturality and
associativity are the sheaf versions of Stacks Project Tags 0FJC and 0FJD.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
* [The Stacks Project, Tag 0FJC](https://stacks.math.columbia.edu/tag/0FJC)
* [The Stacks Project, Tag 0FJD](https://stacks.math.columbia.edu/tag/0FJD)
-/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {n r : ℕ} {E : FixedRank X n} {G : FixedRank X r}
  {M : X.Modules} {f : E.obj.obj ⟶ M} {g : M ⟶ G.obj.obj} {hz : f ≫ g = 0}
  (h : (ShortComplex.mk f g hz).ShortExact)

local notation "D[" d "," A "]" =>
  (Functor.obj (_root_.SheafOfModules.exteriorPower X.sheaf d) A : X.Modules)

/-! ### Morphisms out of tensor products of exterior powers -/

/-- A morphism out of `⋀ᵃ A ⊗ ⋀ᵇ B`, for finite locally free `A` and `B`, is determined by its
values on the sections `(v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ w_b)` over the affine opens. -/
theorem exteriorPower_tensor_hom_ext {A B : X.Modules} [A.IsLocallyFree]
    [A.IsFinitePresentation] [B.IsLocallyFree] [B.IsFinitePresentation] {a b : ℕ}
    {T : X.Modules} {φ ψ : D[a,A] ⊗ D[b,B] ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (v : Fin a → Γ(A, U)) (w : Fin b → Γ(B, U)),
      φ.app U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v))) =
      ψ.app U (tmulRight D[a,A] (L := D[b,B])
        (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
        (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v)))) :
    φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
  rw [← Hom.naturality_apply, ← Hom.naturality_apply]
  -- Over the affine open `U`, the sections of the tensor product are sums of tensors of sections,
  -- and the sections of each exterior power are spanned by wedges.
  refine sections_tensorObj_induction D[a,A] D[b,B] hU (p := fun t ↦ φ.app U t = ψ.app U t) _
    (fun x y hx hy ↦ ?_) fun e t ↦ ?_
  · rw [map_add, map_add, hx, hy]
  -- The sections of the exterior powers are typed as values of `sectionsFunctor U`, whose zero,
  -- addition and scalar multiplication agree with those of `Γ(⋀ᵇ B, U)` only up to unfolding; the
  -- linearity of `tmulRight` is therefore applied with `erw`.
  refine sections_exteriorPower_induction B hU (p := fun e ↦
    φ.app U (tmulRight D[a,A] (L := D[b,B]) e t) = ψ.app U (tmulRight D[a,A] (L := D[b,B]) e t))
    e ?_ (fun e₁ e₂ h₁ h₂ ↦ ?_) (fun c e he ↦ ?_) fun w ↦ ?_
  · erw [tmulRight_zero D[a,A] (L := D[b,B]) t]; rw [map_zero, map_zero]
  · erw [tmulRight_add D[a,A] (L := D[b,B]) e₁ e₂ t]; rw [map_add, map_add, h₁, h₂]
  · erw [tmulRight_smul D[a,A] (L := D[b,B]) c e t]; rw [Hom.app_smul, Hom.app_smul, he]
  let W := tmulRight D[a,A] (L := D[b,B])
    (B.exteriorPowerSections U b (ModuleCat.exteriorPower.mk w))
  refine sections_exteriorPower_induction A hU (p := fun t ↦ φ.app U (W t) = ψ.app U (W t)) t ?_
    (fun t₁ t₂ h₁ h₂ ↦ ?_) (fun c t ht ↦ ?_) fun v ↦ h U hU v w
  · erw [W.map_zero]; rw [map_zero, map_zero]
  · erw [W.map_add]; rw [map_add, map_add, h₁, h₂]
  · erw [W.map_smul]; rw [Hom.app_smul, Hom.app_smul, ht]

/-- Affine opens over which both `E` and `G` have frames. -/
private abbrev FrameOpens (E : FixedRank X n) (G : FixedRank X r) :=
  {U : X.Opens // IsAffineOpen U ∧
    Nonempty (Module.Basis (Fin n) Γ(X, U) Γ(E.obj.obj, U)) ∧
    Nonempty (Module.Basis (Fin r) Γ(X, U) Γ(G.obj.obj, U))}

private lemma isBasis_frameOpens (E : FixedRank X n) (G : FixedRank X r) :
    Opens.IsBasis (Set.range (Subtype.val : FrameOpens E G → X.Opens)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {W x} hx ↦ ?_
  let ranks : Bool → ℕ := fun i ↦ if i then n else r
  let F : (i : Bool) → FixedRank X (ranks i)
    | true => E
    | false => G
  obtain ⟨U, hU, hxU, hUW, b⟩ := FixedRank.exists_isAffineOpen_basis_sections_pi F hx
  exact ⟨U, ⟨⟨U, hU, b true, b false⟩, rfl⟩, hxU, hUW⟩

/-- The section of `⋀ᵈ A` determined by a wedge of sections of `A`. -/
private def wedgeSection {A : X.Modules} {U : X.Opens} {d : ℕ} (v : Fin d → Γ(A, U)) :
    Γ(D[d,A], U) :=
  A.exteriorPowerSections U d (ModuleCat.exteriorPower.mk v)

/-- The section `(v₁ ∧ ⋯ ∧ vₙ) ⊗ (w₁ ∧ ⋯ ∧ wᵣ)` of `⋀ⁿ E ⊗ ⋀ʳ G`. -/
private def tensorWedge (E : FixedRank X n) (G : FixedRank X r) {U : X.Opens}
    (v : Fin n → Γ(E.obj.obj, U)) (w : Fin r → Γ(G.obj.obj, U)) :
    Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U) :=
  tmulRight D[n,E.obj.obj] (wedgeSection w) (wedgeSection v)

private lemma map_tensorWedge {U V : X.Opens} (j : V ⟶ U) (v : Fin n → Γ(E.obj.obj, U))
    (w : Fin r → Γ(G.obj.obj, U)) :
    (D[n,E.obj.obj] ⊗ D[r,G.obj.obj]).presheaf.map j.op (tensorWedge E G v w) =
      tensorWedge E G (E.obj.obj.presheaf.map j.op ∘ v) (G.obj.obj.presheaf.map j.op ∘ w) := by
  simp only [tensorWedge, map_tmulRight]
  simp only [wedgeSection, exteriorPowerSections_restrict_mk, Function.comp_def]

/-- On an affine open, the sections of `⋀ⁿ E ⊗ ⋀ʳ G` are the tensor product of the exterior powers
of the sections. -/
private def tensorWedgeEquiv (E : FixedRank X n) (G : FixedRank X r) {U : X.Opens}
    (hU : IsAffineOpen U) :
    ((⋀[Γ(X, U)]^n Γ(E.obj.obj, U)) ⊗[Γ(X, U)] (⋀[Γ(X, U)]^r Γ(G.obj.obj, U))) ≃ₗ[Γ(X, U)]
      Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U) :=
  (TensorProduct.congr (E.obj.obj.exteriorPowerSectionsEquiv hU n)
    (G.obj.obj.exteriorPowerSectionsEquiv hU r)).trans
    (LinearEquiv.ofBijective _ (bijective_μ_sectionsFunctor D[n,E.obj.obj] D[r,G.obj.obj] hU))

private lemma tensorWedgeEquiv_tmul {U : X.Opens} (hU : IsAffineOpen U)
    (v : Fin n → Γ(E.obj.obj, U)) (w : Fin r → Γ(G.obj.obj, U)) :
    tensorWedgeEquiv E G hU
        (ModuleCat.exteriorPower.mk v ⊗ₜ ModuleCat.exteriorPower.mk w) =
      tensorWedge E G v w := by
  rw [tensorWedge, tmulRight_apply]
  exact congrArg (Functor.LaxMonoidal.μ (sectionsFunctor U) D[n,E.obj.obj] D[r,G.obj.obj]).hom
    ((TensorProduct.congr_tmul (E.obj.obj.exteriorPowerSectionsEquiv hU n)
      (G.obj.obj.exteriorPowerSectionsEquiv hU r) _ _).trans
        (congrArg₂ (· ⊗ₜ[Γ(X, U)] ·) (E.obj.obj.exteriorPowerSectionsEquiv_apply hU n _)
          (G.obj.obj.exteriorPowerSectionsEquiv_apply hU r _)))

include h in
private lemma isQuasicoherent_middle : M.IsQuasicoherent :=
  (isQuasicoherent X).prop_X₂_of_shortExact h inferInstance inferInstance

/-- Over an affine open, sections of the quotient of a short exact sequence with quasi-coherent
end terms lift to the middle term. -/
private lemma exists_comp_eq_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {k : ℕ}
    (w : Fin k → Γ(S.X₃, U)) : ∃ z : Fin k → Γ(S.X₂, U), S.g.app U ∘ z = w :=
  (Scheme.Modules.shortExact_map_sectionsFunctor hS hU).moduleCat_surjective_g.comp_left w

/-- The determinant comparison of the sections over a frame open, from the chosen frames. -/
private def equivOfFrames (U : FrameOpens E G) :
    ((⋀[Γ(X, U.val)]^n Γ(E.obj.obj, U.val)) ⊗[Γ(X, U.val)]
      (⋀[Γ(X, U.val)]^r Γ(G.obj.obj, U.val))) ≃ₗ[Γ(X, U.val)]
      ⋀[Γ(X, U.val)]^(n + r) Γ(M, U.val) := by
  have hs := Scheme.Modules.shortExact_map_sectionsFunctor h U.property.1
  exact TauCeti.exteriorPower.shortExactEquivOfBasis
    hs.moduleCat_injective_f ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      hs.exact) hs.moduleCat_surjective_g
    U.property.2.1.some U.property.2.2.some

/-- The determinant comparison on the sections over a frame open. -/
private def equivOnFrame (U : FrameOpens E G) :
    Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U.val) ≃ₗ[Γ(X, U.val)] Γ(D[n + r,M], U.val) := by
  haveI := isQuasicoherent_middle h
  exact (tensorWedgeEquiv E G U.property.1).symm.trans
    ((equivOfFrames h U).trans (M.exteriorPowerSectionsEquiv U.property.1 _))

private lemma equivOfFrames_apply (U : FrameOpens E G)
    (v : Fin n → Γ(E.obj.obj, U.val)) (z : Fin r → Γ(M, U.val)) :
    equivOfFrames h U
        (exteriorPower.ιMulti Γ(X, U.val) n v ⊗ₜ
          exteriorPower.ιMulti Γ(X, U.val) r (g.app U.val ∘ z)) =
      exteriorPower.ιMulti Γ(X, U.val) (n + r) (Fin.append (f.app U.val ∘ v) z) := by
  have hs := Scheme.Modules.shortExact_map_sectionsFunctor h U.property.1
  exact TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti
    hs.moduleCat_injective_f ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      hs.exact) hs.moduleCat_surjective_g U.property.2.1.some U.property.2.2.some v z

private lemma equivOnFrame_apply (U : FrameOpens E G)
    (v : Fin n → Γ(E.obj.obj, U.val)) (z : Fin r → Γ(M, U.val)) :
    equivOnFrame h U (tensorWedge E G v (g.app U.val ∘ z)) =
      wedgeSection (Fin.append (f.app U.val ∘ v) z) := by
  rw [← tensorWedgeEquiv_tmul U.property.1]
  have := isQuasicoherent_middle h
  simp only [equivOnFrame, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (congrArg (M.exteriorPowerSectionsEquiv U.property.1 (n + r))
    (equivOfFrames_apply h U v z)).trans (M.exteriorPowerSectionsEquiv_apply _ _ _)

include h in
/-- Over a frame open every section of `⋀ⁿ E ⊗ ⋀ʳ G` is a multiple of a tensor of wedges whose
quotient factor is the image of a wedge of sections of `M`. -/
private lemma exists_smul_tensorWedge (U : FrameOpens E G)
    (s : Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U.val)) :
    ∃ (a : Γ(X, U.val)) (v : Fin n → Γ(E.obj.obj, U.val)) (z : Fin r → Γ(M, U.val)),
      s = a • tensorWedge E G v (g.app U.val ∘ z) := by
  let b := U.property.2.1.some
  let c := U.property.2.2.some
  let e := (TensorProduct.congr b.exteriorPowerTopEquiv c.exteriorPowerTopEquiv).trans
    (TensorProduct.lid Γ(X, U.val) Γ(X, U.val))
  have hgen : e (ModuleCat.exteriorPower.mk b ⊗ₜ ModuleCat.exteriorPower.mk c) = 1 := by
    have hw := TensorProduct.congr_tmul b.exteriorPowerTopEquiv c.exteriorPowerTopEquiv
      (exteriorPower.ιMulti _ _ b) (exteriorPower.ιMulti _ _ c)
    exact (congrArg (TensorProduct.lid Γ(X, U.val) Γ(X, U.val)) hw).trans
      (by simp [Module.Basis.det_self])
  have hg := (Scheme.Modules.shortExact_map_sectionsFunctor h U.property.1).moduleCat_surjective_g
  choose z hz using fun j ↦ hg (c j)
  let t := tensorWedgeEquiv E G U.property.1
  have hq : g.app U.val ∘ z = c := funext hz
  have ht : t (ModuleCat.exteriorPower.mk b ⊗ₜ ModuleCat.exteriorPower.mk c) =
      tensorWedge E G b c := tensorWedgeEquiv_tmul U.property.1 b c
  refine ⟨e (t.symm s), b, z, ?_⟩
  rw [hq, ← ht]
  apply t.symm.injective
  apply e.injective
  simp only [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, hgen, smul_eq_mul, mul_one]

private lemma equivOnFrame_restrict {U : X.Opens} {V : FrameOpens E G} (j : V.val ⟶ U)
    (v : Fin n → Γ(E.obj.obj, U)) (z : Fin r → Γ(M, U)) :
    equivOnFrame h V
        ((D[n,E.obj.obj] ⊗ D[r,G.obj.obj]).presheaf.map j.op (tensorWedge E G v (g.app U ∘ z))) =
      D[n + r,M].presheaf.map j.op (wedgeSection (Fin.append (f.app U ∘ v) z)) := by
  rw [map_tensorWedge]
  simp only [wedgeSection, exteriorPowerSections_restrict_mk]
  have hg : G.obj.obj.presheaf.map j.op ∘ (g.app U ∘ z) =
      g.app V.val ∘ (M.presheaf.map j.op ∘ z) :=
    funext fun i ↦ (Hom.naturality_apply g j (z i)).symm
  have hf : f.app V.val ∘ (E.obj.obj.presheaf.map j.op ∘ v) =
      M.presheaf.map j.op ∘ (f.app U ∘ v) :=
    funext fun i ↦ Hom.naturality_apply f j (v i)
  have happ : Fin.append (f.app V.val ∘ (E.obj.obj.presheaf.map j.op ∘ v))
      (M.presheaf.map j.op ∘ z) =
      (fun k ↦ M.presheaf.map j.op (Fin.append (f.app U ∘ v) z k) : Fin (n + r) → Γ(M, V.val)) := by
    rw [hf]
    exact (Fin.comp_append (M.presheaf.map j.op) (f.app U ∘ v) z).symm
  rw [hg, equivOnFrame_apply, happ, wedgeSection]

private lemma equivOnFrame_naturality {U V : FrameOpens E G} (j : V.val ⟶ U.val)
    (s : Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U.val)) :
    equivOnFrame h V ((D[n,E.obj.obj] ⊗ D[r,G.obj.obj]).presheaf.map j.op s) =
      D[n + r,M].presheaf.map j.op (equivOnFrame h U s) := by
  obtain ⟨a, v, z, rfl⟩ := exists_smul_tensorWedge h U s
  simp only [Scheme.Modules.map_smul, LinearEquiv.map_smul, equivOnFrame_apply,
    equivOnFrame_restrict]

/-- The comparison morphism, glued from the comparisons on the frame opens. -/
private def exteriorPowerShortExactHom : D[n,E.obj.obj] ⊗ D[r,G.obj.obj] ⟶ D[n + r,M] :=
  SheafOfModules.homOfIsBasis (isBasis_frameOpens E G) (fun U ↦ (equivOnFrame h U).toLinearMap)
    (equivOnFrame_naturality h)

private lemma exteriorPowerShortExactHom_app_frame (U : FrameOpens E G)
    (s : Γ(D[n,E.obj.obj] ⊗ D[r,G.obj.obj], U.val)) :
    (exteriorPowerShortExactHom h).app U.val s = equivOnFrame h U s :=
  SheafOfModules.homOfIsBasis_app _ _ _ U s

/-- **The determinant of an extension.** For a short exact sequence `0 → E → M → G → 0` of
`𝒪_X`-modules whose end terms are finite locally free of constant ranks `n` and `r`, the
isomorphism `⋀ⁿ E ⊗ ⋀ʳ G ≅ ⋀ⁿ⁺ʳ M` sending `(e₁ ∧ ⋯ ∧ eₙ) ⊗ (g₁ ∧ ⋯ ∧ gᵣ)` to
`e₁ ∧ ⋯ ∧ eₙ ∧ z₁ ∧ ⋯ ∧ zᵣ` for lifts `zⱼ` of the `gⱼ` (`exteriorPowerShortExactIso_hom_app`). -/
def exteriorPowerShortExactIso : D[n,E.obj.obj] ⊗ D[r,G.obj.obj] ≅ D[n + r,M] := by
  have : IsIso (exteriorPowerShortExactHom h) := by
    refine Hom.isIso_of_isBasis _ (isBasis_frameOpens E G) fun U ↦ ?_
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    have he : ⇑((exteriorPowerShortExactHom h).app U.val) = ⇑(equivOnFrame h U) :=
      funext (exteriorPowerShortExactHom_app_frame h U)
    rw [he]
    exact (equivOnFrame h U).bijective
  exact asIso (exteriorPowerShortExactHom h)

/-- On the sections over any open `U`, the determinant comparison sends
`(v₁ ∧ ⋯ ∧ vₙ) ⊗ (g(z₁) ∧ ⋯ ∧ g(zᵣ))` to `f(v₁) ∧ ⋯ ∧ f(vₙ) ∧ z₁ ∧ ⋯ ∧ zᵣ`: the images of the
subsheaf sections come first, followed by the lifts of the quotient sections. -/
@[simp↓] -- Apply the determinant formula before converting the wedges to `exteriorPowerMk`.
theorem exteriorPowerShortExactIso_hom_app {U : X.Opens}
    (v : Fin n → Γ(E.obj.obj, U)) (z : Fin r → Γ(M, U)) :
    (exteriorPowerShortExactIso h).hom.app U
        (tmulRight D[n,E.obj.obj] (G.obj.obj.exteriorPowerSections U r
          (ModuleCat.exteriorPower.mk (g.app U ∘ z)))
          (E.obj.obj.exteriorPowerSections U n (ModuleCat.exteriorPower.mk v))) =
      M.exteriorPowerSections U (n + r)
        (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z)) := by
  -- Both sides are sections of a sheaf; compare them locally on the frame opens, where the
  -- comparison is the glued local one.
  refine TopCat.Presheaf.IsSheaf.section_ext D[n + r,M].isSheaf fun x hx ↦ ?_
  obtain ⟨_, ⟨V, rfl⟩, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_frameOpens E G) hx
  refine ⟨V.val, hVU, hxV, ?_⟩
  let j : V.val ⟶ U := homOfLE hVU
  rw [← Hom.naturality_apply (exteriorPowerShortExactIso h).hom j]
  exact (exteriorPowerShortExactHom_app_frame h V _).trans (equivOnFrame_restrict h j v z)

/-- The inverse determinant comparison sends `f(v₁) ∧ ⋯ ∧ f(vₙ) ∧ z₁ ∧ ⋯ ∧ zᵣ` to
`(v₁ ∧ ⋯ ∧ vₙ) ⊗ (g(z₁) ∧ ⋯ ∧ g(zᵣ))`. -/
@[simp↓] -- Apply the inverse formula before converting the wedge to `exteriorPowerMk`.
theorem exteriorPowerShortExactIso_inv_app {U : X.Opens}
    (v : Fin n → Γ(E.obj.obj, U)) (z : Fin r → Γ(M, U)) :
    (exteriorPowerShortExactIso h).inv.app U
        (M.exteriorPowerSections U (n + r)
          (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z))) =
      tmulRight D[n,E.obj.obj] (G.obj.obj.exteriorPowerSections U r
        (ModuleCat.exteriorPower.mk (g.app U ∘ z)))
        (E.obj.obj.exteriorPowerSections U n (ModuleCat.exteriorPower.mk v)) := by
  rw [← exteriorPowerShortExactIso_hom_app h v z, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply]

/-- The wedge formula characterizes the determinant comparison: a morphism
`⋀ⁿ E ⊗ ⋀ʳ G ⟶ ⋀ⁿ⁺ʳ M` satisfying it on the sections over every affine open is the comparison. -/
theorem eq_exteriorPowerShortExactIso_hom (φ : D[n,E.obj.obj] ⊗ D[r,G.obj.obj] ⟶ D[n + r,M])
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      ∀ (v : Fin n → Γ(E.obj.obj, U)) (z : Fin r → Γ(M, U)),
        φ.app U (tmulRight D[n,E.obj.obj] (G.obj.obj.exteriorPowerSections U r
          (ModuleCat.exteriorPower.mk (g.app U ∘ z)))
          (E.obj.obj.exteriorPowerSections U n (ModuleCat.exteriorPower.mk v))) =
        M.exteriorPowerSections U (n + r)
          (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z))) :
    φ = (exteriorPowerShortExactIso h).hom :=
  exteriorPower_tensor_hom_ext fun U hU v w ↦ by
    obtain ⟨z, rfl⟩ := exists_comp_eq_of_shortExact h hU w
    exact (hφ U hU v z).trans (exteriorPowerShortExactIso_hom_app h v z).symm

/-! ### Naturality and associativity -/

section Naturality

variable {E₁ E₂ : FixedRank X n} {G₁ G₂ : FixedRank X r} {M₁ M₂ : X.Modules}
  {f₁ : E₁.obj.obj ⟶ M₁} {g₁ : M₁ ⟶ G₁.obj.obj} {hz₁ : f₁ ≫ g₁ = 0}
  {f₂ : E₂.obj.obj ⟶ M₂} {g₂ : M₂ ⟶ G₂.obj.obj} {hz₂ : f₂ ≫ g₂ = 0}

/-- **Naturality of the determinant of an extension.** A morphism `φ` from a short exact sequence
`0 → E₁ → M₁ → G₁ → 0` to a short exact sequence `0 → E₂ → M₂ → G₂ → 0`, whose end terms are
finite locally free of constant ranks `n` and `r`, intertwines the determinant comparisons:
`⋀ⁿ⁺ʳ φ₂ ∘ γ₁ = γ₂ ∘ (⋀ⁿ φ₁ ⊗ ⋀ʳ φ₃)`. -/
@[reassoc]
theorem exteriorPowerShortExactIso_naturality (h₁ : (ShortComplex.mk f₁ g₁ hz₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ hz₂).ShortExact)
    (φ : ShortComplex.mk f₁ g₁ hz₁ ⟶ ShortComplex.mk f₂ g₂ hz₂) :
    ((SheafOfModules.exteriorPower X.sheaf n).map φ.τ₁ ⊗ₘ
        (SheafOfModules.exteriorPower X.sheaf r).map φ.τ₃) ≫ (exteriorPowerShortExactIso h₂).hom =
      (exteriorPowerShortExactIso h₁).hom ≫
        (SheafOfModules.exteriorPower X.sheaf (n + r)).map φ.τ₂ := by
  rw [tensorHom_def]
  refine exteriorPower_tensor_hom_ext (A := E₁.obj.obj) (B := G₁.obj.obj) fun U hU v w ↦ ?_
  obtain ⟨z, rfl⟩ := exists_comp_eq_of_shortExact h₁ hU w
  -- Composites act on sections by definition (`Scheme.Modules.Hom.comp_app`), so the commuting
  -- squares of `φ` give equalities of families of sections.
  have h₁₂ : φ.τ₂.app U ∘ f₁.app U ∘ v = f₂.app U ∘ φ.τ₁.app U ∘ v := funext fun i ↦ by
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, φ.comm₁₂]
  have h₃₂ : φ.τ₃.app U ∘ g₁.app U ∘ z = g₂.app U ∘ φ.τ₂.app U ∘ z := funext fun i ↦ by
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, φ.comm₂₃]
  -- Composites of morphisms act on sections by definition, so each side is evaluated step by
  -- step. The exterior powers of the morphisms act on wedges factorwise; `h₃₂` exhibits a lift
  -- of the image of the quotient wedge, so that the wedge formula for `γ₂` applies.
  refine (congrArg (Hom.app (exteriorPowerShortExactIso h₂).hom U).hom
    ((congrArg (Hom.app (D[n,E₂.obj.obj] ◁ (SheafOfModules.exteriorPower X.sheaf r).map φ.τ₃) U).hom
      (whiskerRight_app_tmulRight _ _ _ _)).trans (whiskerLeft_app_tmulRight _ _ _ _))).trans ?_
  rw [exteriorPower_map_app_exteriorPowerSections_mk,
    exteriorPower_map_app_exteriorPowerSections_mk]
  -- The sections of the exterior powers of `E₂` and `G₂` are displayed through the projections of
  -- the short complex; they agree with `E₂.obj.obj` and `G₂.obj.obj` only up to unfolding.
  erw [h₃₂, exteriorPowerShortExactIso_hom_app h₂]
  refine Eq.trans ?_ ((congrArg
    (Hom.app ((SheafOfModules.exteriorPower X.sheaf (n + r)).map φ.τ₂) U).hom
    (exteriorPowerShortExactIso_hom_app h₁ v z)).trans
      (exteriorPower_map_app_exteriorPowerSections_mk _ _ _ _)).symm
  exact congrArg (fun u ↦ M₂.exteriorPowerSections U (n + r) (ModuleCat.exteriorPower.mk u))
    ((congrArg₂ Fin.append h₁₂.symm rfl).trans (Fin.comp_append _ _ _).symm)

end Naturality

section Associativity

/-- A morphism out of `(⋀ᵃ A ⊗ ⋀ᵖ P) ⊗ ⋀^q Q`, for finite locally free `A`, `P` and `Q`, is
determined by its values on the sections `((v₁ ∧ ⋯ ∧ vₐ) ⊗ (w₁ ∧ ⋯ ∧ wₚ)) ⊗ (w'₁ ∧ ⋯ ∧ w'_q)`
over the affine opens. -/
private lemma exteriorPower_tensor_tensor_hom_ext {A P Q : X.Modules} [A.IsLocallyFree]
    [A.IsFinitePresentation] [P.IsLocallyFree] [P.IsFinitePresentation] [Q.IsLocallyFree]
    [Q.IsFinitePresentation] {a p q : ℕ} {T : X.Modules}
    {φ ψ : (D[a,A] ⊗ D[p,P]) ⊗ D[q,Q] ⟶ T}
    (h : ∀ U : X.Opens, IsAffineOpen U → ∀ (v : Fin a → Γ(A, U)) (w : Fin p → Γ(P, U))
      (w' : Fin q → Γ(Q, U)),
      φ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q])
        (Q.exteriorPowerSections U q (ModuleCat.exteriorPower.mk w'))
        (tmulRight D[a,A] (L := D[p,P]) (P.exteriorPowerSections U p (ModuleCat.exteriorPower.mk w))
          (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v)))) =
      ψ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q])
        (Q.exteriorPowerSections U q (ModuleCat.exteriorPower.mk w'))
        (tmulRight D[a,A] (L := D[p,P]) (P.exteriorPowerSections U p (ModuleCat.exteriorPower.mk w))
          (A.exteriorPowerSections U a (ModuleCat.exteriorPower.mk v))))) :
    φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  refine Scheme.Modules.sections_ext_of_isAffineOpen fun U hU hUV ↦ ?_
  rw [← Hom.naturality_apply, ← Hom.naturality_apply]
  -- As in `exteriorPower_tensor_hom_ext`, reduce over the affine open `U` to tensors of wedges,
  -- one factor at a time; `erw` applies the linearity of `tmulRight` across the identification
  -- of `sectionsFunctor U` with sections.
  refine sections_tensorObj_induction (D[a,A] ⊗ D[p,P]) D[q,Q] hU
    (p := fun t ↦ φ.app U t = ψ.app U t) _ (fun x y hx hy ↦ ?_) fun e t ↦ ?_
  · rw [map_add, map_add, hx, hy]
  refine sections_exteriorPower_induction Q hU (p := fun e ↦
    φ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q]) e t) =
      ψ.app U (tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q]) e t)) e ?_ (fun e₁ e₂ h₁ h₂ ↦ ?_)
    (fun c e he ↦ ?_) fun w' ↦ ?_
  · erw [tmulRight_zero (D[a,A] ⊗ D[p,P]) (L := D[q,Q]) t]; rw [map_zero, map_zero]
  · erw [tmulRight_add (D[a,A] ⊗ D[p,P]) (L := D[q,Q]) e₁ e₂ t]
    rw [map_add, map_add, h₁, h₂]
  · erw [tmulRight_smul (D[a,A] ⊗ D[p,P]) (L := D[q,Q]) c e t]
    rw [Hom.app_smul, Hom.app_smul, he]
  let W := tmulRight (D[a,A] ⊗ D[p,P]) (L := D[q,Q])
    (Q.exteriorPowerSections U q (ModuleCat.exteriorPower.mk w'))
  refine sections_tensorObj_induction D[a,A] D[p,P] hU (p := fun t ↦
    φ.app U (W t) = ψ.app U (W t)) t (fun x y hx hy ↦ ?_) fun e t ↦ ?_
  · erw [W.map_add]; rw [map_add, map_add, hx, hy]
  refine sections_exteriorPower_induction P hU (p := fun e ↦
    φ.app U (W (tmulRight D[a,A] (L := D[p,P]) e t)) =
      ψ.app U (W (tmulRight D[a,A] (L := D[p,P]) e t))) e ?_ (fun e₁ e₂ h₁ h₂ ↦ ?_)
    (fun c e he ↦ ?_) fun w ↦ ?_
  · erw [tmulRight_zero D[a,A] (L := D[p,P]) t, W.map_zero]; rw [map_zero, map_zero]
  · erw [tmulRight_add D[a,A] (L := D[p,P]) e₁ e₂ t, W.map_add]; rw [map_add, map_add, h₁, h₂]
  · erw [tmulRight_smul D[a,A] (L := D[p,P]) c e t, W.map_smul]
    rw [Hom.app_smul, Hom.app_smul, he]
  let W' := W ∘ₗ tmulRight D[a,A] (L := D[p,P])
    (P.exteriorPowerSections U p (ModuleCat.exteriorPower.mk w))
  refine sections_exteriorPower_induction A hU (p := fun t ↦ φ.app U (W' t) = ψ.app U (W' t)) t
    ?_ (fun t₁ t₂ h₁ h₂ ↦ ?_) (fun c t ht ↦ ?_) fun v ↦ h U hU v w w'
  · erw [W'.map_zero]; rw [map_zero, map_zero]
  · erw [W'.map_add]; rw [map_add, map_add, h₁, h₂]
  · erw [W'.map_smul]; rw [Hom.app_smul, Hom.app_smul, ht]

variable {a p q : ℕ} {A : FixedRank X a} {B : FixedRank X (a + p)} {P : FixedRank X p}
  {Q : FixedRank X q} {D : FixedRank X (p + q)} {C : X.Modules}
  {f₁ : A.obj.obj ⟶ B.obj.obj} {g₁ : B.obj.obj ⟶ P.obj.obj} {hz₁ : f₁ ≫ g₁ = 0}
  {f₂ : B.obj.obj ⟶ C} {g₂ : C ⟶ Q.obj.obj} {hz₂ : f₂ ≫ g₂ = 0}
  {f₃ : P.obj.obj ⟶ D.obj.obj} {g₃ : D.obj.obj ⟶ Q.obj.obj} {hz₃ : f₃ ≫ g₃ = 0}
  {f₄ : A.obj.obj ⟶ C} {g₄ : C ⟶ D.obj.obj} {hz₄ : f₄ ≫ g₄ = 0}

/-- **Associativity of the determinant of an extension.** For a filtration `A ⊆ B ⊆ C` with
finite locally free subquotients `P = B / A`, `Q = C / B` and `D = C / A` of constant ranks,
given by short exact sequences `0 → A → B → P → 0`, `0 → B → C → Q → 0`, `0 → P → D → Q → 0`
and `0 → A → C → D → 0` whose maps are compatible (`f₁ ≫ f₂ = f₄`, `g₄ ≫ g₃ = g₂` and
`f₂ ≫ g₄ = g₁ ≫ f₃`), the two ways of identifying `⋀ᵃ A ⊗ ⋀ᵖ P ⊗ ⋀^q Q` with `⋀ᵃ⁺ᵖ⁺q C` through
the determinant comparisons agree: first combining `A` with `P` and then with `Q`, or first `P`
with `Q` and then `A` with the result. -/
@[reassoc]
theorem exteriorPowerShortExactIso_assoc (h₁ : (ShortComplex.mk f₁ g₁ hz₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ hz₂).ShortExact) (h₃ : (ShortComplex.mk f₃ g₃ hz₃).ShortExact)
    (h₄ : (ShortComplex.mk f₄ g₄ hz₄).ShortExact) (hf : f₁ ≫ f₂ = f₄) (hg : g₄ ≫ g₃ = g₂)
    (hfg : f₂ ≫ g₄ = g₁ ≫ f₃) :
    ((exteriorPowerShortExactIso h₁).hom ▷ D[q,Q.obj.obj]) ≫ (exteriorPowerShortExactIso h₂).hom =
      (α_ _ _ _).hom ≫ (D[a,A.obj.obj] ◁ (exteriorPowerShortExactIso h₃).hom) ≫
        (exteriorPowerShortExactIso h₄).hom ≫
          eqToHom (congrArg (fun k ↦ D[k,C]) (add_assoc a p q).symm) := by
  refine exteriorPower_tensor_tensor_hom_ext (A := A.obj.obj) (P := P.obj.obj) (Q := Q.obj.obj)
    fun U hU v w w' ↦ ?_
  obtain ⟨y, rfl⟩ := exists_comp_eq_of_shortExact h₁ hU w
  obtain ⟨z, rfl⟩ := exists_comp_eq_of_shortExact h₂ hU w'
  -- Composites act on sections by definition (`Scheme.Modules.Hom.comp_app`), so the
  -- compatibilities of the four sequences give equalities of families of sections.
  have hv : f₂.app U ∘ f₁.app U ∘ v = f₄.app U ∘ v := funext fun i ↦ by
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hf]
  have hz : g₂.app U ∘ z = g₃.app U ∘ g₄.app U ∘ z := funext fun i ↦ by
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hg]
  have hy : Fin.append (f₃.app U ∘ g₁.app U ∘ y) (g₄.app U ∘ z) =
      g₄.app U ∘ Fin.append (f₂.app U ∘ y) z := by
    rw [Fin.comp_append]
    congr 1
    funext i
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hfg]
  -- The left-hand side: `γ₁` on the first two factors, then `γ₂`.
  refine ((congrArg (Hom.app (exteriorPowerShortExactIso h₂).hom U).hom
    ((whiskerRight_app_tmulRight _ _ _ _).trans
      (congrArg _ (exteriorPowerShortExactIso_hom_app h₁ v y)))).trans
        (exteriorPowerShortExactIso_hom_app h₂ _ z)).trans ?_
  -- The right-hand side: reassociate, apply `γ₃` to the last two factors, then `γ₄`, and reindex
  -- the wedge along `a + (p + q) = a + p + q`. The lift `g₄ ∘ z` of the last factor and the
  -- relation `hy` let the wedge formulas for `γ₃` and `γ₄` apply; `erw` is needed as in
  -- `exteriorPowerShortExactIso_naturality`.
  erw [hz]
  refine Eq.symm ((congrArg (Hom.app ((D[a,A.obj.obj] ◁ (exteriorPowerShortExactIso h₃).hom) ≫
    (exteriorPowerShortExactIso h₄).hom ≫
      eqToHom (congrArg (fun k ↦ D[k,C]) (add_assoc a p q).symm)) U).hom
    (associator_hom_app_tmulRight _ _ _ _)).trans ((congrArg (Hom.app
      ((exteriorPowerShortExactIso h₄).hom ≫
        eqToHom (congrArg (fun k ↦ D[k,C]) (add_assoc a p q).symm)) U).hom
    ((whiskerLeft_app_tmulRight _ _ _ _).trans (congrArg (fun s ↦ tmulRight D[a,A.obj.obj]
      (L := D[p + q,D.obj.obj]) s _) (exteriorPowerShortExactIso_hom_app h₃ _ _)))).trans ?_))
  erw [hy]
  refine ((congrArg (Hom.app (eqToHom (congrArg (fun k ↦ D[k,C]) (add_assoc a p q).symm)) U).hom
    (exteriorPowerShortExactIso_hom_app h₄ v _)).trans
      (eqToHom_app_exteriorPowerSections_mk C (add_assoc a p q).symm _ _)).trans ?_
  refine congrArg (fun u ↦ C.exteriorPowerSections U (a + p + q) (ModuleCat.exteriorPower.mk u)) ?_
  exact ((congrArg (Fin.append · z) ((Fin.comp_append _ _ _).trans
    (congrArg (Fin.append · (f₂.app U ∘ y)) hv))).trans
      (Fin.append_assoc _ _ _)).symm

end Associativity

/-! ### The determinant of an extension of vector bundles -/

section Determinant

variable {F : FixedRank X (n + r)} {f : E.obj.obj ⟶ F.obj.obj} {g : F.obj.obj ⟶ G.obj.obj}
  {hz : f ≫ g = 0}

/-- The underlying sheaf of `det E` is the top exterior power of the underlying sheaf of `E`. -/
private def determinantObjIso {d : ℕ} (E : FixedRank X d) :
    ((determinant X d).obj E).obj ≅ D[d,E.obj.obj] :=
  eqToIso (determinant_obj_obj E)

/-- **The determinant of an extension of vector bundles.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves of constant ranks `n`, `n + r` and `r`, the
isomorphism `det E ⊗ det G ≅ det F` of invertible sheaves, given on sections by
`exteriorPowerShortExactIso`: the subsheaf factor comes first. -/
def determinantShortExactIso (h : (ShortComplex.mk f g hz).ShortExact) :
    InvertibleSheaf.tensorProduct ((determinant X n).obj E) ((determinant X r).obj G) ≅
      (determinant X (n + r)).obj F :=
  ObjectProperty.isoMk _ (InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    (determinantObjIso E ⊗ᵢ determinantObjIso G) ≪≫ exteriorPowerShortExactIso h ≪≫
      (determinantObjIso F).symm)

/-- The underlying morphism of `determinantShortExactIso` is the determinant comparison
`exteriorPowerShortExactIso` of the underlying sheaves, after identifying the tensor product of
invertible sheaves with the monoidal tensor product. -/
theorem determinantShortExactIso_hom_hom (h : (ShortComplex.mk f g hz).ShortExact) :
    (determinantShortExactIso h).hom.hom =
      (InvertibleSheaf.tensorProductObjIso _ _).hom ≫
        (eqToHom (determinant_obj_obj E) ⊗ₘ eqToHom (determinant_obj_obj G)) ≫
          (exteriorPowerShortExactIso h).hom ≫ eqToHom (determinant_obj_obj F).symm :=
  (rfl)

end Determinant

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {n r : ℕ} {E : FixedRank X n} {G : FixedRank X r}
  {F : FixedRank X (n + r)} {f : E.obj.obj ⟶ F.obj.obj} {g : F.obj.obj ⟶ G.obj.obj}
  {hz : f ≫ g = 0}

/-- **The determinant is multiplicative on extensions.** For a short exact sequence
`0 → E → F → G → 0` of finite locally free sheaves of constant ranks `n`, `n + r` and `r`, the
class of `det F` in the Picard group is the product of the classes of `det E` and `det G`. -/
theorem mk_determinant_obj_of_shortExact (h : (ShortComplex.mk f g hz).ShortExact) :
    mk ((determinant X (n + r)).obj F) =
      mk ((determinant X n).obj E) * mk ((determinant X r).obj G) := by
  rw [← mk_tensorProduct, mk_eq_mk_iff]
  exact ⟨(ObjectProperty.ι _).mapIso (determinantShortExactIso h).symm⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
