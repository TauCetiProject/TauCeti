/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Prod
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.WeakApproximation
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Weak approximation for the adelic unitary group

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`), `G(s) = G_∞(s) × G_f` its adelic unitary group and
`Γ_V ⊆ G(s)` its rational points, and let `S` be a finite set of finite places of `E`, with
`T = S ∪ conj S` (`NumberField.IsCMField.conjClosure`). This file proves **weak approximation**
(`TauCeti.FramedHermitianSpace.denseRange_mul_ofFinite`): the products `γ * (1, h)` with
`γ ∈ Γ_V` and `h ∈ G_f` trivial at the places of `T` are dense in `G(s)`. Equivalently
(`NumberField.IsCMField.CompletionsAt.topologicalClosure_map_unitaryGroupOf_eq`), the rational
points `U(J)(E)` are dense in the unitary group of `J` over the product `E_∞ × E_T` of the
infinite adeles and the completions at the places of `T` (`NumberField.IsCMField.CompletionsAt`).

The equivalent form is the approximation theorem for unitary groups by Cayley coordinates,
`Matrix.unitaryGroupOf.topologicalClosure_map_eq_of_exists_star_ne`, applied to the dense
embedding `E → E_∞ × E_T` into a finite product of fields. To pass to `G(s)`, read `g ∈ G(s)`
through the frame, `g ↦ x g x⁻¹ ∈ U(J)`, at the infinite places and at `T`, and carry the
approximating rational points back with the extension by the identity matrix outside `T`
(`NumberField.IsCMField.CompletionsAt.extendGL`). This approximates the truncation of `g` that
keeps its components at infinity and at `T` and is `1` elsewhere
(`TauCeti.FramedHermitianSpace.prodMap_cutGL_mem_closure`), and an element of `G_f` trivial on `T`
corrects the remaining components.

## Main results

* `NumberField.IsCMField.CompletionsAt.topologicalClosure_map_unitaryGroupOf_eq`: `U(J)(E)` is
  dense in `U(J)(E_∞ × E_T)`.
* `TauCeti.FramedHermitianSpace.prodMap_cutGL_mem_closure`: the rational points of `V` are dense
  in `G(s)` at the infinite places and at the places of `T`.
* `TauCeti.FramedHermitianSpace.denseRange_mul_ofFinite`: weak approximation, the density of the
  products `γ * (1, h)` in `G(s)`.
* `TauCeti.FramedHermitianSpace.exists_finiteRationalEmbedding_mul_mem_integralOn`: every
  `g ∈ G_f` is moved by a rational point to an element integral at finitely many given places.
* `TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`: the classes `Γ_{V,f} \ G_f / J` have
  representatives integral at finitely many given places.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 7.

## Attribution

Weak approximation is `New.Space.weak_approximation` in [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file `src/Lib/Adelic/Unitary/WeakApproximation.lean`.
That proof works with continuous ring homomorphisms from the adeles to normed fields; the
formalization here is independent of that code and instead goes through the ring `E_∞ × E_T` and
the matrix-group approximation theorem already in Tau Ceti.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
  Topology
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Weak approximation at infinity and at finitely many places**, for the unitary group of a
nondegenerate hermitian matrix `J` over a CM field `E`: the rational points `U(J)(E)` are dense in
the unitary group `U(J)(E_∞ × E_T)` over the product of the infinite adeles and the completions at
the places of `T = S ∪ conj S`. -/
theorem topologicalClosure_map_unitaryGroupOf_eq (S : Finset (HeightOneSpectrum (𝓞 E)))
    {J : Matrix ι ι E} (hJ : J.IsHermitian) (hJ' : IsUnit J) :
    ((unitaryGroupOf J).map (GeneralLinearGroup.map
        (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S)))).topologicalClosure =
      unitaryGroupOf (J.map (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S))) := by
  obtain ⟨I, _, L, _, ⟨e⟩⟩ := CompletionsAt.exists_ringEquiv_pi S
  -- Complex conjugation is not the identity on a CM field.
  exact unitaryGroupOf.topologicalClosure_map_eq_of_exists_star_ne e
    (CompletionsAt.denseRange_algebraMap_prod S) (fun x ↦ algebraMap_star_comm x) two_ne_zero
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) hJ hJ'

end NumberField.IsCMField.CompletionsAt

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FramedHermitianSpace

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The conjugate `x h x⁻¹` of an element `h` of `G(s)` by the frame `x` of `V`, read at the
infinite places and at the places of `T = S ∪ conj S`, preserves the form of the Gram matrix `J`
of `V` over `E_∞ × E_T`: the frame pulls `J` back to `diag(s)` at infinity and to `1_n` at the
finite places. -/
theorem prodEquivGL_symm_conj_mem_unitaryGroupOf (S : Finset (HeightOneSpectrum (𝓞 E)))
    (h : adelicUnitaryGroup E s) :
    (prodEquivGL ι (InfiniteAdeleRing E) (CompletionsAt E S)).symm
        (V.frame.1 * (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 * V.frame.1⁻¹,
          GeneralLinearGroup.map (CompletionsAt.restrict S)
            (V.frame.2 * (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹)) ∈
      unitaryGroupOf (V.gram.map (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S))) := by
  -- The components of the diagonal embedding `E → E_∞ × E_T`.
  have h₁ : (V.gram.map (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S))).map Prod.fst =
      V.gram.map (algebraMap E (InfiniteAdeleRing E)) := by
    ext i j
    simp only [Matrix.map_apply, Prod.algebraMap_apply]
  have h₂ : (V.gram.map (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S))).map Prod.snd =
      (V.gram.map (algebraMap E 𝔸ᶠ[E])).map (CompletionsAt.restrict S) := by
    ext i j
    simp only [Matrix.map_apply, Prod.algebraMap_apply, CompletionsAt.algebraMap_def]
  -- The inverse frame pulls `diag(s)` and `1_n` back to `J`.
  have hx₁ := conjTranspose_mul_mul_mul_of_star_mul_mul_eq V.star_mul_gram_mul_fst
    (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) (↑V.frame.1⁻¹ : Matrix ι ι _)
  have hx₂ := conjTranspose_mul_mul_mul_of_star_mul_mul_eq V.star_mul_gram_mul_snd
    (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) (↑V.frame.2⁻¹ : Matrix ι ι _)
  rw [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    ← star_eq_conjTranspose] at hx₁ hx₂
  have hg₂ : (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 ∈ unitaryGroupOf 1 := by
    rw [unitaryGroupOf_one]
    exact h.property.2
  rw [prodEquivGL_symm_mem_unitaryGroupOf_iff, h₁, h₂]
  refine ⟨?_, map_mem_unitaryGroupOf CompletionsAt.restrict_star ?_⟩
  · simpa only [inv_inv] using inv_mul_mul_mem_unitaryGroupOf hx₁.symm h.property.1
  · simpa only [inv_inv] using inv_mul_mul_mem_unitaryGroupOf hx₂.symm hg₂

/-- The rational points of `V`, read through the frame at the infinite places and at the places
of `T = S ∪ conj S`, are the rational points of `U(J)` over `E_∞ × E_T`. -/
theorem prodEquivGL_symm_conj_rationalEmbedding (S : Finset (HeightOneSpectrum (𝓞 E)))
    (γ : unitaryGroupOf V.gram) :
    (prodEquivGL ι (InfiniteAdeleRing E) (CompletionsAt E S)).symm
        (V.frame.1 * (V.rationalEmbedding γ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 *
            V.frame.1⁻¹,
          GeneralLinearGroup.map (CompletionsAt.restrict S)
            (V.frame.2 * (V.rationalEmbedding γ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 *
              V.frame.2⁻¹)) =
      GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S))
        (γ : GL ι E) := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  simp only [coe_rationalEmbedding, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left,
    coe_prodEquivGL_symm_apply, Matrix.of_apply, GeneralLinearGroup.map_apply]
  rw [Prod.algebraMap_apply, CompletionsAt.algebraMap_def]

/-- **The rational points are dense at infinity and at `T = S ∪ conj S`.** For `g ∈ G(s)`, the
element with the components of `g` at the infinite places and at the places of `T`, and `1`
elsewhere, is a limit of the same truncations of the rational points of `V`. The truncation is
`(g_∞, g_f) ↦ (g_∞, e_T • g_f + (1 - e_T) • 1)`, the cut along the idempotent `e_T ∈ 𝔸_f` with
component `1` on `T` and `0` elsewhere. -/
theorem prodMap_cutGL_mem_closure (S : Finset (HeightOneSpectrum (𝓞 E)))
    (g : adelicUnitaryGroup E s) :
    Prod.map id (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL
        (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) ∈
      closure (Set.range fun γ : unitaryGroupOf V.gram ↦
        Prod.map id (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL
          (V.rationalEmbedding γ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])) := by
  set π : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] → GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] :=
    Prod.map id (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL
  -- `Ψ` carries a matrix over `E_∞ × E_T` back by the frame and extends it by `1` outside `T`.
  let Ψ : GL ι (InfiniteAdeleRing E × CompletionsAt E S) →
      GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] := fun y ↦
    (π V.frame)⁻¹ * Prod.map id (CompletionsAt.extendGL S ι) (prodEquivGL ι _ _ y) * π V.frame
  have hΨ : Continuous Ψ := (continuous_const.mul ((continuous_id.prodMap
    (CompletionsAt.continuous_extendGL S ι)).comp continuous_prodEquivGL)).mul continuous_const
  -- `Ψ` undoes reading `h` through the frame at infinity and at `T`, up to the truncation `π`.
  have hΨc (h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) :
      Ψ ((prodEquivGL ι _ _).symm (V.frame.1 * h.1 * V.frame.1⁻¹,
        GeneralLinearGroup.map (CompletionsAt.restrict S) (V.frame.2 * h.2 * V.frame.2⁻¹))) =
        π h := by
    simp only [Ψ, π, MulEquiv.apply_symm_apply, Prod.map, id,
      CompletionsAt.extendGL_map_restrict, map_mul, map_inv]
    refine Prod.ext ?_ ?_ <;> simp [mul_assoc]
  -- Read through the frame, `g` lies in the closure of the rational points of `U(J)`.
  have hmem := V.prodEquivGL_symm_conj_mem_unitaryGroupOf S g
  rw [← CompletionsAt.topologicalClosure_map_unitaryGroupOf_eq S V.isHermitian_gram V.isUnit_gram,
    ← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hmem
  have hlim := mem_closure_image hΨ.continuousAt hmem
  rw [hΨc] at hlim
  refine closure_mono ?_ hlim
  rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
  refine ⟨⟨γ, hγ⟩, ?_⟩
  dsimp only
  rw [← hΨc, prodEquivGL_symm_conj_rationalEmbedding]

/-- **Weak approximation** for the adelic unitary group of a hermitian space `V` with an adelic
frame over a CM field `E`. For a finite set `S` of finite places, the products `γ * (1, h)`, with
`γ` a rational point of `V` (`Γ_V`) and `h ∈ G_f` with component `1` at every place of
`S ∪ conj S`, are dense in `G(s) = G_∞(s) × G_f`. So the rational points of `V` are dense at the
infinite places and at the places of `S` together. -/
theorem denseRange_mul_ofFinite (S : Finset (HeightOneSpectrum (𝓞 E))) :
    DenseRange fun p : V.rationalPoints ×
        finiteAdelicUnitaryGroup.supportedOn E ι (conjClosure S)ᶜ ↦
      (p.1 : adelicUnitaryGroup E s) * adelicUnitaryGroup.ofFinite E s p.2 := by
  intro g
  set π : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] → GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] :=
    Prod.map id (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL
  -- `g = π g * ((π g)⁻¹ * g)` is a limit of the `π γ * ((π g)⁻¹ * g) = γ * (1, h)`, `γ ∈ Γ_V`.
  have hlim := mem_closure_image
    (f := fun y ↦ y * ((π g)⁻¹ * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])))
    (continuous_id.mul continuous_const).continuousAt (V.prodMap_cutGL_mem_closure S g)
  rw [mul_inv_cancel_left] at hlim
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono ?_ hlim
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  let ρ := adelicUnitaryGroup.finitePart E s (V.rationalEmbedding γ)
  let c := finiteAdelicUnitaryGroup.cut E ι (conjClosure S) (preimage_conjPlace_conjClosure S)
  -- The correction `h = ρ⁻¹ * c ρ * (c g_f)⁻¹ * g_f` is trivial on `T`.
  refine ⟨_, ⟨(⟨V.rationalEmbedding γ, V.rationalPoints_def ▸ MonoidHom.mem_range.2 ⟨γ, rfl⟩⟩,
    ⟨ρ⁻¹ * c ρ * (c (adelicUnitaryGroup.finitePart E s g))⁻¹ *
      adelicUnitaryGroup.finitePart E s g, ?_⟩), rfl⟩, ?_⟩
  · refine finiteAdelicUnitaryGroup.mem_supportedOn_iff.2 fun w hw ↦ ?_
    simp [c, finiteAdelicUnitaryGroup.proj_cut_of_mem _ _ (not_not.1 hw)]
  · refine Prod.ext ?_ ?_
    · simp [π]
    · simp [π, ρ, c, finiteAdelicUnitaryGroup.coe_cut, mul_assoc]

/-- **Rational points make a point integral at finitely many places.** For a finite set `S` of
finite places and `g ∈ G_f`, some rational point `γ` has `γ_f g` integral at every place of `S`. -/
theorem exists_finiteRationalEmbedding_mul_mem_integralOn (S : Finset (HeightOneSpectrum (𝓞 E)))
    (g : finiteAdelicUnitaryGroup E ι) :
    ∃ γ : unitaryGroupOf V.gram,
      V.finiteRationalEmbedding γ * g ∈ finiteAdelicUnitaryGroup.integralOn E ι S := by
  -- The open set of the `a ∈ G(s)` with `a_f g` integral on `S` contains `(1, g⁻¹)`, so it meets
  -- the dense set of the `γ * (1, h)`, and `h` is `1` on `S`.
  have hopen : IsOpen {a : adelicUnitaryGroup E s | adelicUnitaryGroup.finitePart E s a * g ∈
      finiteAdelicUnitaryGroup.integralOn E ι S} :=
    (finiteAdelicUnitaryGroup.isOpen_integralOn _).preimage
      ((adelicUnitaryGroup.continuous_finitePart s).mul continuous_const)
  obtain ⟨⟨⟨a, ha⟩, h⟩, hmem⟩ := (V.denseRange_mul_ofFinite S).exists_mem_open hopen
    ⟨adelicUnitaryGroup.ofFinite E s g⁻¹, by
      simpa only [Set.mem_ofPred_eq, adelicUnitaryGroup.finitePart_ofFinite, inv_mul_cancel]
        using one_mem _⟩
  obtain ⟨γ, rfl⟩ := (V.rationalPoints_def ▸ ha : a ∈ V.rationalEmbedding.range)
  refine ⟨γ, finiteAdelicUnitaryGroup.mem_integralOn_iff.mpr fun v hv ↦ ?_⟩
  -- `h` is trivial at `v ∈ S`, so the component of `(γ (1, h))_f g` at `v` is that of `γ_f g`.
  have hh := finiteAdelicUnitaryGroup.mem_supportedOn_iff.mp h.property v fun hv' ↦ hv' (Or.inl hv)
  simpa only [map_mul, adelicUnitaryGroup.finitePart_ofFinite, finitePart_rationalEmbedding, hh,
    mul_one] using finiteAdelicUnitaryGroup.mem_integralOn_iff.mp hmem v hv

/-- **Representatives integral at finitely many places.** For a finite set `S` of finite places,
the classes `Γ_{V,f} \ G_f / J` have a family of representatives whose components at every place
of `S` lie in `GL_n(𝒪_v)`. -/
theorem exists_rep_mem_integralOn (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
        (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι,
      (∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q) ∧
        ∀ q, c q ∈ finiteAdelicUnitaryGroup.integralOn E ι
          (S : Set (HeightOneSpectrum (𝓞 E))) := by
  choose γ hγ using fun q : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E ι)) (J : Set (finiteAdelicUnitaryGroup E ι)) ↦
      V.exists_finiteRationalEmbedding_mul_mem_integralOn S q.out
  refine ⟨fun q ↦ V.finiteRationalEmbedding (γ q) * q.out, fun q ↦ ?_, hγ⟩
  rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
  exact ⟨(V.finiteRationalEmbedding (γ q))⁻¹, inv_mem (V.finiteRationalPoints_def ▸ ⟨γ q, rfl⟩),
    1, one_mem _, by rw [DoubleCoset.out_eq', inv_mul_cancel_left, mul_one]⟩

end FramedHermitianSpace

end TauCeti
