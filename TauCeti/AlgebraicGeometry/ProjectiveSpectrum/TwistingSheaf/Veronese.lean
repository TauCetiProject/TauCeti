/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.FiniteSet

/-!
# Twisting sheaves and Veronese subalgebras

Let `A = ⨁ₙ 𝒜 n` be an `ℕ`-graded commutative `R`-algebra, `d ≠ 0`, and let
`A^{(d)} = ⨁ₖ 𝒜 (d k)` be its Veronese subalgebra (`TauCeti.GradedAlgebra.veronese`),
with grading `TauCeti.GradedAlgebra.veroneseGrading`.
The inverse of the isomorphism `AlgebraicGeometry.Proj.veroneseIso : Proj A^{(d)} ≅ Proj A`
sends a point `q` of `Proj A` to its contraction `q ∩ A^{(d)}`
(`AlgebraicGeometry.Proj.toIdeal_asHomogeneousIdeal_veroneseIso_inv`).

Over it, a local fraction `r / s` of degree `n` for `A^{(d)}` (so `r ∈ 𝒜 (d j)`, `s ∈ 𝒜 (d i)` and
`j = i + n`) is a local fraction of degree `d n` for `A`. We construct the induced pullback of
sections of twisting sheaves

`Γ(U, 𝒪_{Proj A^{(d)}}(n)) → Γ(V, 𝒪_{Proj A}(d n))`

for `V` contained in the preimage of `U` (`AlgebraicGeometry.Proj.twistingSheaf.comapVeronese`):
it applies the maps of localizations `A^{(d)}_{q ∩ A^{(d)}} → A_q`
(`Localization.localRingHom`) pointwise. This is the map underlying the
identification of `𝒪(n)` on `Proj A^{(d)}` with `𝒪(d n)` on `Proj A`
(Stacks, Lemma 27.11.8 (0B5J)). Let `g ∈ A^{(d)}` be homogeneous of positive degree `e` in the
grading of `A^{(d)}`, so of degree `d e` in `A`. For `U = D₊(g) ⊆ Proj A^{(d)}` and `V` its full
preimage `D₊(g) ⊆ Proj A`, the pullback is bijective
(`AlgebraicGeometry.Proj.twistingSheaf.bijective_comapVeronese_basicOpen`): both sides are the
fractions `r / gᵏ` with `r ∈ 𝒜 (d (k e + n))`.

The construction uses the pointwise pullback of localization-valued functions along a continuous
map and a ring homomorphism contracting prime ideals
(`AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.comapFun`). Preservation of local fractions
with the specified degree change is proved by
`AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.isLocallyFraction_comapFun`. Together these
also give the pullback along `Proj.map` (`AlgebraicGeometry.Proj.twistingSheaf.comap`); here the
inclusion `A^{(d)} → A` multiplies degrees by `d`.

## Main definitions

* `AlgebraicGeometry.Proj.twistingSheaf.comapVeronese`: the pullback of sections
  `Γ(U, 𝒪_{Proj A^{(d)}}(n)) → Γ(V, 𝒪_{Proj A}(d n))`.

## Main results

* `AlgebraicGeometry.Proj.twistingSheaf.comapVeronese_const`: the pullback of the fraction `r / s`
  is the fraction `r / s`.
* `AlgebraicGeometry.Proj.twistingSheaf.comapVeronese_toTwistingSheaf`: the section `r / 1` of
  degree `j` over `A^{(d)}` pulls back to the section `r / 1` of degree `d j` over `A`.
* `AlgebraicGeometry.Proj.twistingSheaf.bijective_comapVeronese_basicOpen`: for `g ∈ A^{(d)}`
  homogeneous of positive degree, the pullback from `D₊(g) ⊆ Proj A^{(d)}` to its full preimage
  `D₊(g) ⊆ Proj A` is bijective.
* `AlgebraicGeometry.Proj.twistingSheaf.comap_comapVeronese_comap_eq`: the pullback along the
  Veronese contraction is natural with respect to graded ring homomorphisms, which makes the
  comparisons glue over the charts of a relative `Proj`.
* `AlgebraicGeometry.Proj.pullbackVeroneseTwistingSheafIso`: for the inverse Veronese isomorphism
  `v : Proj A ⟶ Proj A^{(d)}`, the canonical isomorphism `v^* 𝒪(n) ≅ 𝒪(d n)`.

## References

* [Stacks, Lemma 27.11.8 (0B5J)](https://stacks.math.columbia.edu/tag/0B5J)
-/

public section

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace TauCeti.GradedAlgebra ProjectiveSpectrum.TwistingSheaf

universe u

variable {R : Type*} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {d : ℕ} [NeZero d]

namespace Proj.twistingSheaf

variable {n : ℤ} {U : (Proj (veroneseGrading 𝒜 d)).Opens} {V : (Proj 𝒜).Opens}
  (hUV : V ≤ (veroneseIso 𝒜 d).inv ⁻¹ᵁ U)

/-- **Pullback of sections of twisting sheaves along the Veronese contraction**: for `V ⊆ Proj A`
contained in the preimage of `U ⊆ Proj A^{(d)}` under `Proj A ≅ Proj A^{(d)}`, the map
`Γ(U, 𝒪_{Proj A^{(d)}}(n)) → Γ(V, 𝒪_{Proj A}(d n))` applying the maps of localizations
`A^{(d)}_{q ∩ A^{(d)}} → A_q` pointwise. -/
def comapVeronese :
    Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U) →+ Γ(twistingSheaf 𝒜 (d * n), V) where
  toFun s := ⟨comapFun (veroneseIso 𝒜 d).inv.base.hom (veronese 𝒜 d).val.toRingHom
      (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d) hUV s.val,
    isLocallyFraction_comapFun (δ := (d * ·)) (fun _ _ ↦ mem_veroneseGrading.mp)
      (fun i j h ↦ by push_cast; rw [h]; ring) s.property⟩
  map_zero' := ext fun _ ↦ (comapFun_apply ..).trans (map_zero _)
  -- Section addition reduces pointwise here. `add_apply` does not unify with the codomain's
  -- inferred addition through the unexposed localization addition instance.
  map_add' _ _ := ext fun _ ↦ (comapFun_apply ..).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (comapFun_apply ..).symm (comapFun_apply ..).symm))

/-- The value of a pulled-back section at `q` is the image of its value at `q ∩ A^{(d)}`. -/
@[simp]
theorem comapVeronese_apply (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) (q : V) :
    letI := ProjectiveSpectrum.isPrime ((veroneseIso 𝒜 d).inv q.val)
    letI := ProjectiveSpectrum.isPrime q.val
    (comapVeronese hUV s).val q =
      Localization.localRingHom _ _ (veronese 𝒜 d).val.toRingHom
        (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d q.val)
        (s.val (⟨(veroneseIso 𝒜 d).inv q.val, hUV q.property⟩ : U)) :=
  comapFun_apply ..

/-- The pullback along the Veronese contraction commutes with restriction. -/
@[simp]
theorem res_comapVeronese {V' : (Proj 𝒜).Opens} (i : V' ⟶ V)
    (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    (twistingSheaf 𝒜 (d * n)).presheaf.map i.op (comapVeronese hUV s) =
      comapVeronese (i.le.trans hUV) s :=
  -- after the rewrites the two sides evaluate `s` at the same point, given by different proofs
  ext fun _ ↦ by rw [res_apply, comapVeronese_apply, comapVeronese_apply]; rfl

/-- Pulling back the restriction of a section along the Veronese contraction is pulling back the
section. -/
@[simp]
theorem comapVeronese_res {U' : (Proj (veroneseGrading 𝒜 d)).Opens} (i : U' ⟶ U)
    (hU'V : V ≤ (veroneseIso 𝒜 d).inv ⁻¹ᵁ U')
    (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    comapVeronese hU'V ((twistingSheaf (veroneseGrading 𝒜 d) n).presheaf.map i.op s) =
      comapVeronese (hU'V.trans (Scheme.Hom.preimage_mono _ i.le)) s :=
  -- after the rewrites the two sides evaluate `s` at the same point, given by different proofs
  ext fun _ ↦ by rw [comapVeronese_apply, comapVeronese_apply, res_apply]; rfl

/-- The pullback of the fraction `r / s` of degree `n` over `A^{(d)}` is the same fraction, of
degree `d n`, over `A`. -/
@[simp]
theorem comapVeronese_const {i j : ℕ} (h : (j : ℤ) = i + n) (r s : veronese 𝒜 d)
    (hr : r ∈ veroneseGrading 𝒜 d j) (hs : s ∈ veroneseGrading 𝒜 d i)
    (hU : U ≤ basicOpen _ s) :
    comapVeronese hUV (const h r s hr hs U hU) =
      const (i := d * i) (j := d * j) (by push_cast; rw [h]; ring) (r : A) (s : A)
        (mem_veroneseGrading.mp hr) (mem_veroneseGrading.mp hs) V
        ((hUV.trans (Scheme.Hom.preimage_mono _ hU)).trans
          (veroneseIso_inv_preimage_basicOpen 𝒜 d s).le) :=
  ext <| comapFun_const (toIdeal_asHomogeneousIdeal_veroneseIso_inv 𝒜 d) hUV (δ := (d * ·))
    (fun _ _ ↦ mem_veroneseGrading.mp) (fun i j h ↦ by push_cast; rw [h]; ring) h r s hr hs hU

/-- The section `r / 1` induced by an element `r` of degree `j` of `A^{(d)}` pulls back to the
section `r / 1` induced by `r` as an element of degree `d j` of `A`. -/
@[simp]
theorem comapVeronese_toTwistingSheaf {j : ℕ} (h : (j : ℤ) = n) (r : veroneseGrading 𝒜 d j) :
    comapVeronese hUV (toTwistingSheaf (veroneseGrading 𝒜 d) h U r) =
      toTwistingSheaf 𝒜 (j := d * j) (by rw [← h]; push_cast; rfl) V
        ⟨r, mem_veroneseGrading.mp r.property⟩ := by
  rw [toTwistingSheaf_eq_const, comapVeronese_const, toTwistingSheaf_eq_const]
  exact const_ext (by simp)

/-- **Pullback along the Veronese contraction is bijective on standard opens.** For `g ∈ A^{(d)}`
homogeneous of positive degree, the preimage of `D₊(g) ⊆ Proj A^{(d)}` is `D₊(g) ⊆ Proj A`
(`AlgebraicGeometry.Proj.veroneseIso_inv_preimage_basicOpen`), and the pullback
`Γ(D₊(g), 𝒪_{Proj A^{(d)}}(n)) → Γ(D₊(g), 𝒪_{Proj A}(d n))` is bijective: both sides are the
fractions `r / gᵏ` with `r ∈ 𝒜 (d (k e + n))`, where `e > 0` is the degree of `g` in the grading of
`A^{(d)}`, so that `g ∈ 𝒜 (d e)`. -/
theorem bijective_comapVeronese_basicOpen {e : ℕ} {g : veronese 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d e) (he : 0 < e) :
    Function.Bijective (comapVeronese (n := n) (U := basicOpen (veroneseGrading 𝒜 d) g)
      (V := basicOpen 𝒜 (g : A)) (veroneseIso_inv_preimage_basicOpen 𝒜 d g).ge) := by
  have hgA : (g : A) ∈ 𝒜 (d * e) := mem_veroneseGrading.mp hg
  have hde : 0 < d * e := Nat.mul_pos (NeZero.pos d) he
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ ?_, fun t ↦ ?_⟩
  · -- `s = r / gᵏ` over `A^{(d)}` vanishes over `A`, so a power of `g` kills `r` in `A^{(d)}`
    obtain ⟨k, j, h, r, hr, rfl⟩ := exists_eq_const_basicOpen (𝒜 := veroneseGrading 𝒜 d) hg he s
    obtain ⟨N, hN⟩ := (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hde hgA) ..).1
      ((comapVeronese_const ..).symm.trans hs)
    exact (const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem _ he hg) ..).2
      ⟨N, Subtype.ext (by simpa using hN)⟩
  · obtain ⟨k, j, h, r, hr, rfl⟩ := exists_eq_const_basicOpen (𝒜 := 𝒜) hgA hde t
    -- the numerator has degree `j = d (k e + n)`, so it lies in `A^{(d)}`
    have hnn : (0 : ℤ) ≤ k * e + n := by
      have hj := Int.natCast_nonneg j
      push_cast at h
      rw [h, mul_left_comm (k : ℤ), ← mul_add] at hj
      exact nonneg_of_mul_nonneg_right hj (by exact_mod_cast NeZero.pos d)
    have hj' : ((k * e + n).toNat : ℤ) = k * e + n := Int.toNat_of_nonneg hnn
    have hjd' : (j : ℤ) = d * (k * e + n).toNat := by rw [h, hj']; push_cast; ring
    have hjd : j = d * (k * e + n).toNat := by exact_mod_cast hjd'
    have hr' : r ∈ 𝒜 (d * (k * e + n).toNat) := hjd ▸ hr
    have hgk : g ^ k ∈ veroneseGrading 𝒜 d (k * e) := by
      simpa [mul_comm] using SetLike.pow_mem_graded k hg
    refine ⟨const (i := k * e) (j := (k * e + n).toNat) (by rw [hj']; push_cast; ring)
      ⟨r, mem_veronese_of_mem hr'⟩ (g ^ k) (mem_veroneseGrading.mpr hr') hgk _
      fun x hx hgk ↦ hx (x.isPrime.mem_of_pow_mem k hgk), ?_⟩
    exact (comapVeronese_const ..).trans (const_ext (by simp [mul_comm]))

/-- Pullback along the Veronese contraction is linear over pullback of functions. -/
theorem comapVeronese_smul
    (a : Γ(Proj (veroneseGrading 𝒜 d), U)) (s : Γ(twistingSheaf (veroneseGrading 𝒜 d) n, U)) :
    comapVeronese hUV (a • s) =
      (veroneseIso 𝒜 d).inv.appLE U V hUV a • comapVeronese hUV s := by
  refine ext fun x ↦ ?_
  -- At each point, scalar multiplication is multiplication in the prime localization.
  rw [comapVeronese_apply, smul_apply, smul_apply, comapVeronese_apply, map_mul,
    val_veroneseIso_inv_appLE_apply]
  -- The evaluations use the same point with different membership proofs.
  rfl

end Proj.twistingSheaf

section Naturality

namespace Proj.twistingSheaf

variable {R₁ A₁ R₂ A₂ B₁ B₂ τ₁ τ₂ : Type u} [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
  [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
  {𝒜₁ : ℕ → Submodule R₁ A₁} [GradedAlgebra 𝒜₁] {𝒜₂ : ℕ → Submodule R₂ A₂} [GradedAlgebra 𝒜₂]
  [CommRing B₁] [SetLike τ₁ B₁] [AddSubgroupClass τ₁ B₁] {ℬ₁ : ℕ → τ₁} [GradedRing ℬ₁]
  [CommRing B₂] [SetLike τ₂ B₂] [AddSubgroupClass τ₂ B₂] {ℬ₂ : ℕ → τ₂} [GradedRing ℬ₂]

/-- **The Veronese comparison of twisting sheaves is natural.** Let `ψᵢ : Bᵢ → Aᵢ^{(d)}` be graded
ring homomorphisms into Veronese subalgebras, and `r : A₁ → A₂`, `r' : B₁ → B₂` graded ring
homomorphisms with `ψ₂ ∘ r' = r^{(d)} ∘ ψ₁`, where `r^{(d)}` is the restriction of `r` to the
Veronese subalgebras. Then pulling a section of `𝒪(n)` on `Proj B₁` back along `ψ₁`, then to
`𝒪(d n)` on `Proj A₁` along the Veronese contraction, then along `r`, agrees with pulling it back
along `r'`, then `ψ₂`, then the Veronese contraction of `A₂`, over any opens for which both
composites are defined. -/
theorem comap_comapVeronese_comap_eq
    (ψ₁ : ℬ₁ →+*ᵍ veroneseGrading 𝒜₁ d)
    (hψ₁ : HomogeneousIdeal.irrelevant (veroneseGrading 𝒜₁ d) ≤
      (HomogeneousIdeal.irrelevant ℬ₁).map ψ₁)
    (ψ₂ : ℬ₂ →+*ᵍ veroneseGrading 𝒜₂ d)
    (hψ₂ : HomogeneousIdeal.irrelevant (veroneseGrading 𝒜₂ d) ≤
      (HomogeneousIdeal.irrelevant ℬ₂).map ψ₂)
    (r : 𝒜₁ →+*ᵍ 𝒜₂)
    (hr : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map r)
    (r' : ℬ₁ →+*ᵍ ℬ₂)
    (hr' : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map r')
    (e : ψ₂.comp r' = (veroneseMap d r).comp ψ₁) {n : ℤ}
    {W : (Proj ℬ₁).Opens} {W₁ : (Proj (veroneseGrading 𝒜₁ d)).Opens} {V₁ : (Proj 𝒜₁).Opens}
    {W₂ : (Proj ℬ₂).Opens} {W₂' : (Proj (veroneseGrading 𝒜₂ d)).Opens} {V₂ : (Proj 𝒜₂).Opens}
    (h₁ : W₁.carrier ⊆ ProjectiveSpectrum.comap ψ₁ hψ₁ ⁻¹' W.carrier)
    (h₂ : V₁ ≤ (veroneseIso 𝒜₁ d).inv ⁻¹ᵁ W₁)
    (h₃ : V₂.carrier ⊆ ProjectiveSpectrum.comap r hr ⁻¹' V₁.carrier)
    (h₄ : W₂.carrier ⊆ ProjectiveSpectrum.comap r' hr' ⁻¹' W.carrier)
    (h₅ : W₂'.carrier ⊆ ProjectiveSpectrum.comap ψ₂ hψ₂ ⁻¹' W₂.carrier)
    (h₆ : V₂ ≤ (veroneseIso 𝒜₂ d).inv ⁻¹ᵁ W₂') (s : Γ(twistingSheaf ℬ₁ n, W)) :
    comap r hr h₃ (comapVeronese h₂ (comap ψ₁ hψ₁ h₁ s)) =
      comapVeronese h₆ (comap ψ₂ hψ₂ h₅ (comap r' hr' h₄ s)) := by
  have e (b : B₁) : ((ψ₂ (r' b) : veronese 𝒜₂ d) : A₂) = r (ψ₁ b : A₁) := by
    simpa only [GradedRingHom.comp_apply, coe_veroneseMap_apply] using
      congrArg Subtype.val (DFunLike.congr_fun e b)
  -- the two ways of pulling points of `Proj 𝒜₂` back to `Proj ℬ₁` agree
  have hP (y : Proj 𝒜₂) : ProjectiveSpectrum.comap ψ₁ hψ₁
      ((veroneseIso 𝒜₁ d).inv (ProjectiveSpectrum.comap r hr y)) =
        ProjectiveSpectrum.comap r' hr' (ProjectiveSpectrum.comap ψ₂ hψ₂
          ((veroneseIso 𝒜₂ d).inv y)) := by
    refine ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective (Ideal.ext fun b ↦ ?_))
    have h₁ := mem_asHomogeneousIdeal_veroneseIso_inv 𝒜₁ d (ProjectiveSpectrum.comap r hr y) (ψ₁ b)
    have h₂ := mem_asHomogeneousIdeal_veroneseIso_inv 𝒜₂ d y (ψ₂ (r' b))
    exact (h₁.trans (iff_of_eq (congrArg (· ∈ y.asHomogeneousIdeal) (e b).symm))).trans h₂.symm
  refine ext fun z ↦ ?_
  obtain ⟨W₀, hzW₀, iW₀, i, j, h, a, t, ha, ht, hW₀, hs⟩ :=
    exists_const s _ (h₁ (h₂ (h₃ z.property)))
  let V₀ : (Proj 𝒜₂).Opens :=
    V₂ ⊓ (map r hr ≫ (veroneseIso 𝒜₁ d).inv ≫ map ψ₁ hψ₁) ⁻¹ᵁ W₀
  have hz : z.val ∈ V₀ := ⟨z.property, hzW₀⟩
  have hV₀ : V₀.carrier ⊆ ProjectiveSpectrum.comap r hr ⁻¹'
      ((veroneseIso 𝒜₁ d).inv ⁻¹ᵁ (map ψ₁ hψ₁ ⁻¹ᵁ W₀)).carrier := fun _ hy ↦ hy.2
  have hV₀' : V₀ ≤ (veroneseIso 𝒜₂ d).inv ⁻¹ᵁ (map ψ₂ hψ₂ ⁻¹ᵁ (map r' hr' ⁻¹ᵁ W₀)) :=
    fun y hy ↦ show _ ∈ W₀ from hP y ▸ hy.2
  have k₁ : (map ψ₁ hψ₁ ⁻¹ᵁ W₀).carrier ⊆ ProjectiveSpectrum.comap ψ₁ hψ₁ ⁻¹' W₀.carrier :=
    fun _ h ↦ h
  have k₂ : (map r' hr' ⁻¹ᵁ W₀).carrier ⊆ ProjectiveSpectrum.comap r' hr' ⁻¹' W₀.carrier :=
    fun _ h ↦ h
  have k₃ : (map ψ₂ hψ₂ ⁻¹ᵁ (map r' hr' ⁻¹ᵁ W₀)).carrier ⊆
      ProjectiveSpectrum.comap ψ₂ hψ₂ ⁻¹' (map r' hr' ⁻¹ᵁ W₀).carrier :=
    fun _ h ↦ h
  have hL : (twistingSheaf 𝒜₂ (d * n)).presheaf.map (homOfLE inf_le_left : V₀ ⟶ V₂).op
      (comap r hr h₃ (comapVeronese h₂ (comap ψ₁ hψ₁ h₁ s))) =
        comap r hr hV₀ (comapVeronese (U := map ψ₁ hψ₁ ⁻¹ᵁ W₀) le_rfl
          (comap ψ₁ hψ₁ k₁ ((twistingSheaf ℬ₁ n).presheaf.map iW₀.op s))) :=
    ext fun _ ↦ by simp only [res_apply, comap_apply, comapVeronese_apply]; rfl
  have hR : (twistingSheaf 𝒜₂ (d * n)).presheaf.map (homOfLE inf_le_left : V₀ ⟶ V₂).op
      (comapVeronese h₆ (comap ψ₂ hψ₂ h₅ (comap r' hr' h₄ s))) =
        comapVeronese hV₀'
          (comap ψ₂ hψ₂ k₃ (comap r' hr' k₂ ((twistingSheaf ℬ₁ n).presheaf.map iW₀.op s))) :=
    ext fun _ ↦ by simp only [res_apply, comap_apply, comapVeronese_apply]; rfl
  rw [hs] at hL hR
  have eL := (congrArg (comap r hr hV₀) ((congrArg (comapVeronese (𝒜 := 𝒜₁) (d := d)
    (U := map ψ₁ hψ₁ ⁻¹ᵁ W₀) le_rfl) (comap_const ψ₁ hψ₁ k₁ h a t ha ht hW₀)).trans
      (comapVeronese_const _ _ _ _ _ _ _))).trans (comap_const r hr hV₀ _ _ _ _ _ _)
  have eR := (congrArg (comapVeronese (𝒜 := 𝒜₂) (d := d) hV₀') ((congrArg (comap ψ₂ hψ₂ k₃)
    (comap_const r' hr' k₂ h a t ha ht hW₀)).trans (comap_const ψ₂ hψ₂ k₃ _ _ _ _ _ _))).trans
      (comapVeronese_const _ _ _ _ _ _ _)
  refine congrArg (fun u ↦ u.val ⟨z.val, hz⟩)
    ((hL.trans eL).trans ((const_ext ?_).trans (eR.symm.trans hR.symm)))
  simp only [e]

end Proj.twistingSheaf

end Naturality


namespace Proj

open Scheme.Modules twistingSheaf

variable (𝒜 d) in
/-- The comparison `𝒪(n) ⟶ v_* 𝒪(d n)` for `v : Proj A ⟶ Proj A^{(d)}` the inverse Veronese
isomorphism. It pulls sections back by the inclusion on localizations, following
`AlgebraicGeometry.Proj.twistingSheafMap` with degrees rescaled by `d`. -/
def veroneseTwistingSheafMap (n : ℤ) :
    twistingSheaf (veroneseGrading 𝒜 d) n ⟶
      (pushforward (veroneseIso 𝒜 d).inv).obj (twistingSheaf 𝒜 (d * n)) where
  val := {
    app U := ModuleCat.ofHom (X := (twistingSheaf (veroneseGrading 𝒜 d) n).val.obj U)
      (Y := ((pushforward (veroneseIso 𝒜 d).inv).obj (twistingSheaf 𝒜 (d * n))).val.obj U)
        { toFun := comapVeronese (U := U.unop) le_rfl
          map_add' := map_add _
          map_smul' a s := (comapVeronese_smul le_rfl a s).trans
            (congrArg (· • comapVeronese (𝒜 := 𝒜) (d := d) (U := U.unop) le_rfl s)
              (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) a)) }
    naturality i := ModuleCat.hom_ext (LinearMap.ext fun s ↦
      (comapVeronese_res i.unop le_rfl s).trans (res_comapVeronese le_rfl _ s).symm) }

/-- The comparison on sections is `comapVeronese` to the full preimage of the open. -/
@[simp]
theorem veroneseTwistingSheafMap_app (n : ℤ) (U : (Proj (veroneseGrading 𝒜 d)).Opens) :
    (veroneseTwistingSheafMap 𝒜 d n).app U = AddCommGrpCat.ofHom
      (comapVeronese (U := U) le_rfl) :=
  (rfl)

/-- The section comparison `𝒪(n) ⟶ v_* 𝒪(d n)` along the inverse Veronese isomorphism `v`
is an isomorphism of sheaves of modules. -/
instance isIso_veroneseTwistingSheafMap (n : ℤ) : IsIso (veroneseTwistingSheafMap 𝒜 d n) := by
  -- It suffices to check bijectivity on the basis of positive-degree standard opens.
  refine Hom.isIso_of_isBasis _ (isBasis_basicOpen_pos (veroneseGrading 𝒜 d))
    fun ⟨k, f⟩ ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  rw [veroneseTwistingSheafMap_app]
  let U := basicOpen (veroneseGrading 𝒜 d) (f : veronese 𝒜 d)
  have aux (W : (Proj 𝒜).Opens) (h : W = (veroneseIso 𝒜 d).inv ⁻¹ᵁ U)
      (hb : Function.Bijective (comapVeronese (n := n) h.le)) :
      Function.Bijective (comapVeronese (n := n) (U := U) le_rfl) :=
    h ▸ hb
  exact aux _ (veroneseIso_inv_preimage_basicOpen 𝒜 d f).symm
    (bijective_comapVeronese_basicOpen f.property k.pos)

variable (𝒜 d) in
/-- The pullback of `𝒪(n)` along `Proj A ⟶ Proj A^{(d)}` is canonically `𝒪(d n)`
(Stacks, Lemma 27.11.8). -/
def pullbackVeroneseTwistingSheafIso (n : ℤ) :
    (pullback (veroneseIso 𝒜 d).inv).obj (twistingSheaf (veroneseGrading 𝒜 d) n) ≅
      twistingSheaf 𝒜 (d * n) :=
  asIso ((pullback (veroneseIso 𝒜 d).inv).map (veroneseTwistingSheafMap 𝒜 d n) ≫
    (pullbackPushforwardAdjunction (veroneseIso 𝒜 d).inv).counit.app _)

/-- The pullback comparison is adjoint to the map that pulls back sections. -/
@[simp]
theorem pullbackVeroneseTwistingSheafIso_hom (n : ℤ) :
    (pullbackVeroneseTwistingSheafIso 𝒜 d n).hom =
      ((pullbackPushforwardAdjunction (veroneseIso 𝒜 d).inv).homEquiv _ _).symm
        (veroneseTwistingSheafMap 𝒜 d n) := by
  rw [pullbackVeroneseTwistingSheafIso, asIso_hom, Adjunction.homEquiv_counit]

end Proj

end AlgebraicGeometry
