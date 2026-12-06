/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.TrivialLine
public import TauCeti.Geometry.Contact.OneJet.Legendrian
public import TauCeti.Geometry.Contact.OneJet.Levi
public import TauCeti.Geometry.Contact.PrescribedDerivative.Distribution
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedDifferential

/-!
# Legendrian neighbourhoods modelled on the first jets of a line bundle

Let `D` be a contact structure on a manifold `M` of dimension `2 n + 1`, given by its hyperplanes
alone, and let `ι : Λ → M` be a Legendrian embedding of an `n`-manifold. The contact line
`TM ⧸ D` restricted to `Λ` may be a nontrivial line bundle, in which case no contact form is
defined near `ι(Λ)` and the one-jet space `T^* Λ × ℝ` with its form `dz - λ` is not a model of a
neighbourhood. This file proves that the first-jet bundle `J¹V` of a line bundle `V` isomorphic to
that contact line is one, with its Cartan contact structure
(`TauCeti.FirstJetBundle.cartanDistribution`): a neighbourhood of `ι(Λ)` is contactomorphic to a
neighbourhood of the zero section of `J¹V`, each point `ι q` corresponding to the zero jet over
`q` (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_map_mfderiv_cartanDistribution_eq`).
Neither compactness of `Λ` nor closedness of `ι(Λ)` is assumed. The identification of `V` with
the contact line is a linear map `λ q : T_(ι q) M → V q` with kernel `D (ι q)`, continuous in the
preferred local frames of `V`.

By the neighbourhood theorem with prescribed first-order data for contact structures
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq`), it suffices to find,
smoothly along the zero section, linear isomorphisms `A q` from the tangent space of `J¹V` at the
zero jet over `q` to `T_(ι q) M` which extend `dι_q`, pull `D` back to the Cartan distribution and
carry its Levi form to that of `D`. Call `A q` a *first-order model* with factor `c > 0` when it
moreover carries the Cartan form to `c` times `λ q`. Write a tangent vector of the Cartan
distribution at the zero jet as `(a, B)`, for a tangent vector `a` of the zero section and the
vertical vector of a homomorphism `B : T_q Λ → V q`; its Levi form is the tautological pairing
`B' a - B a'` (`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution_zeroSection`).

* **Convexity.** First-order models at a point form a convex set. For two of them, `A₁` and `A₂`
  with factors `c₁` and `c₂`, the map `c₂ A₁ - c₁ A₂` sends each vertical vector `B` to a vector
  Levi orthogonal to the tangent image of `ι`, hence into that image, which is maximal isotropic
  (`TauCeti.IsLegendrianImmersion.mem_range_mfderiv_of_distributionLeviForm_eq_zero`). Writing it
  as `dι (e B)`, the isotropy of the vertical images under `A₁` makes `B ↦ e B` symmetric, and then
  the symmetrized cross terms of the Levi pairings of `A₁` and `A₂` are `(c₁ + c₂)` times the
  tautological pairing.
* **Local models.** Over the domain `W` of a first-jet chart, `V` is trivial. The Legendrian
  neighbourhood theorem with trivial contact line
  (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_kerDistribution_eq_contactization`), applied
  once to `ι` over `W` and once to the zero section of `J¹V` over `W`, gives charts `φ₂` and `φ₁`
  from the one-jet space of `W`. The differential of `φ₂ ∘ φ₁⁻¹` along the zero section is a smooth
  family of first-order models over `W`.
* **Gluing.** A smooth partition of unity subordinate to these domains glues the local families,
  by convexity, to a smooth family of first-order models along all of `Λ`.

The contactomorphism produced is not claimed to induce the given identification `λ` of contact
lines along `Λ`.

## Main results

* `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_map_mfderiv_cartanDistribution_eq`: the
  Legendrian neighbourhood theorem for contact structures, with the first-jet bundle of the
  contact line as model.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (neighbourhood theorems for Legendrian submanifolds).
-/

public section

noncomputable section

open Bundle Set Function Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothEmbedding

open FirstJetBundle

variable {F G M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {D : Π x : M, Submodule ℝ (TangentSpace J x)}
  {E H Λ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Λ] [ChartedSpace H Λ] [IsManifold I ∞ Λ]
  {V : Λ → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ q, AddCommGroup (V q)]
  [∀ q, Module ℝ (V q)] [∀ q, TopologicalSpace (V q)] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]

/-! ### First-order models along the zero section -/

/-- The Levi form of `D` at `ι q`, read in `V q` through `λ q`, whose kernel is `D (ι q)`. -/
private def leviPairing (ι : Λ → M) (lam : Π q, TangentSpace J (ι q) →L[ℝ] V q)
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q)) (q : Λ) :
    D (ι q) →ₗ[ℝ] D (ι q) →ₗ[ℝ] V q :=
  (distributionLeviForm D (ι q)).compr₂ ((D (ι q)).liftQ (lam q).toLinearMap (hlam q).ge)

/-- A **first-order model** at `q` with factor `c > 0`: a linear map `A` from the tangent space of
`J¹V` at the zero jet over `q` to the tangent space of `M` at `ι q` which extends `dι_q` along the
zero section, carries the Cartan form to `c` times `λ q`, and carries the Levi form of the Cartan
distribution, the tautological pairing `(a, B), (a', B') ↦ B' a - B a'`, to `c` times the Levi form
of `D` read through `λ q`. -/
private structure IsModel (ι : Λ → M) (lam : Π q, TangentSpace J (ι q) →L[ℝ] V q)
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q)) (q : Λ)
    (A : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q))
    (c : ℝ) : Prop where
  pos : 0 < c
  zero : ∀ a, A (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) q a) = mfderiv I J ι q a
  line : ∀ w, lam q (A w) = c • cartanForm I ℝ V
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w
  levi : ∀ (a a' : TangentSpace I q) (B B' : TangentSpace I q →L[ℝ] V q)
    (h : A ((Bundle.zeroSectionTangentEquiv (I := I) q).symm (a, ofDeriv I ℝ q B)) ∈ D (ι q))
    (h' : A ((Bundle.zeroSectionTangentEquiv (I := I) q).symm (a', ofDeriv I ℝ q B')) ∈ D (ι q)),
    leviPairing ι lam hlam q ⟨_, h⟩ ⟨_, h'⟩ = c • (B' a - B a')

section Model

variable {ι : Λ → M} {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
  {hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q)} {q : Λ}
  {A A₁ A₂ : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
    (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q)}
  {c c₁ c₂ : ℝ}

/-- A first-order model sends the vectors `(a, B)` of the Cartan distribution at the zero jet
into `D`. -/
private theorem IsModel.mem (hA : IsModel ι lam hlam q A c) (a : TangentSpace I q)
    (B : TangentSpace I q →L[ℝ] V q) :
    A ((Bundle.zeroSectionTangentEquiv (I := I) q).symm (a, ofDeriv I ℝ q B)) ∈ D (ι q) := by
  rw [← hlam q, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hA.line,
    (mem_cartanDistribution_iff_cartanForm_eq_zero (I := I) (F := ℝ) (V := V)).1
      (zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution q a B), smul_zero]
  rfl

/-- The tangent vector `(a, B)` of the Cartan distribution at the zero jet is the sum of the
tangent vector `a` of the zero section and the vertical vector given by `B`. -/
private theorem zeroSectionTangentEquiv_symm_eq_add (a : TangentSpace I q)
    (B : TangentSpace I q →L[ℝ] V q) :
    (Bundle.zeroSectionTangentEquiv (I := I) q).symm (a, ofDeriv I ℝ q B) =
      mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) q a +
        (Bundle.zeroSectionTangentEquiv (I := I) q).symm (0, ofDeriv I ℝ q B) :=
  Bundle.zeroSectionTangentEquiv_symm_eq q a _

/-- The differential of a horizontal map, as a map into `D`. -/
private def horizontalVec (hι : IsHorizontalMap I D ι) (q : Λ) :
    TangentSpace I q →ₗ[ℝ] D (ι q) :=
  (mfderiv I J ι q).toLinearMap.codRestrict _ (hι.mfderiv_mem q)

/-- The image under a first-order model of the vertical vector of the Cartan distribution given
by `B`, as a vector of `D`. -/
private def IsModel.vert (hA : IsModel ι lam hlam q A c)
    (B : TangentSpace I q →L[ℝ] V q) : D (ι q) :=
  ⟨_, hA.mem 0 B⟩

/-- The image under a first-order model of `(a, B)`, as a vector of `D`, splits into the images
of `a` and of the vertical vector of `B`. -/
private theorem IsModel.split (hι : IsHorizontalMap I D ι)
    (hA : IsModel ι lam hlam q A c) (a : TangentSpace I q) (B : TangentSpace I q →L[ℝ] V q) :
    (⟨_, hA.mem a B⟩ : D (ι q)) = horizontalVec hι q a + hA.vert B := by
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, horizontalVec, LinearMap.codRestrict_apply,
    ContinuousLinearMap.coe_coe, IsModel.vert, zeroSectionTangentEquiv_symm_eq_add a B, map_add,
    hA.zero]

/-- The vertical vector of `B = 0` has image zero. -/
private theorem IsModel.vert_zero (hA : IsModel ι lam hlam q A c) : hA.vert 0 = 0 :=
  Subtype.ext <| by simp only [IsModel.vert, map_zero, Prod.mk_zero_zero, ZeroMemClass.coe_zero]

/-- The Levi pairing of the images of `(a, B)` and `(a', B')` under one first-order model. -/
private theorem IsModel.leviPairing_add (hι : IsHorizontalMap I D ι)
    (hA : IsModel ι lam hlam q A c) (a a' : TangentSpace I q) (B B' : TangentSpace I q →L[ℝ] V q) :
    leviPairing ι lam hlam q (horizontalVec hι q a + hA.vert B)
        (horizontalVec hι q a' + hA.vert B') = c • (B' a - B a') := by
  rw [← hA.split hι, ← hA.split hι]
  exact hA.levi a a' B B' _ _

omit [TopologicalSpace Λ] [TopologicalSpace (TotalSpace ℝ V)] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] in
/-- The Levi pairing is alternating. -/
private theorem leviPairing_swap (x z : D (ι q)) :
    leviPairing ι lam hlam q x z = -leviPairing ι lam hlam q z x := by
  simp only [leviPairing, LinearMap.compr₂_apply, distributionLeviForm_swap z x, map_neg]

omit [TopologicalSpace (TotalSpace ℝ V)] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I] in
/-- The tangent image of a Legendrian immersion is isotropic for the Levi pairing. -/
private theorem leviPairing_horizontalVec [Nonempty M] (hι : IsLegendrianImmersion I D ι)
    (e e' : TangentSpace I q) :
    leviPairing ι lam hlam q (horizontalVec hι.isHorizontalMap q e)
      (horizontalVec hι.isHorizontalMap q e') = 0 := by
  have hD := hι.isContactDistribution
  have h : distributionLeviForm D (ι q) (horizontalVec hι.isHorizontalMap q e)
      (horizontalVec hι.isHorizontalMap q e') = 0 :=
    hι.isHorizontalMap.distributionLeviForm_eq_zero hD.isContMDiffDistribution
      hD.finrank_sub_one_add_one le_rfl ((hι.isImmersion.contMDiff q).of_le (by simp)) e e'
  rw [leviPairing, LinearMap.compr₂_apply, h, map_zero]

/-- A first-order model with factor `c` pairs `dι e` with the image of the vertical vector of `B`
to `c • B e`. -/
private theorem IsModel.leviPairing_horizontalVec_vert (hι : IsHorizontalMap I D ι)
    (hA : IsModel ι lam hlam q A c) (e : TangentSpace I q) (B : TangentSpace I q →L[ℝ] V q) :
    leviPairing ι lam hlam q (horizontalVec hι q e) (hA.vert B) = c • B e := by
  simpa [hA.vert_zero] using hA.leviPairing_add hι e 0 0 B

/-- The images of vertical vectors under one first-order model are Levi isotropic. -/
private theorem IsModel.leviPairing_vert (hι : IsHorizontalMap I D ι)
    (hA : IsModel ι lam hlam q A c) (B B' : TangentSpace I q →L[ℝ] V q) :
    leviPairing ι lam hlam q (hA.vert B) (hA.vert B') = 0 := by
  simpa using hA.leviPairing_add hι 0 0 B B'

/-- **Two first-order models differ on vertical vectors by tangent vectors of `ι`.** For
first-order models `A₁` and `A₂` with factors `c₁` and `c₂`, `c₂ A₁ - c₁ A₂` sends each vertical
vector of the Cartan distribution to a vector which is Levi orthogonal to the tangent image of `ι`,
so into that image, since it is maximal isotropic. -/
private theorem IsModel.exists_smul_vert_eq (hι : IsLegendrianImmersion I D ι)
    (h₁ : IsModel ι lam hlam q A₁ c₁) (h₂ : IsModel ι lam hlam q A₂ c₂)
    (B : TangentSpace I q →L[ℝ] V q) :
    ∃ e, c₂ • h₁.vert B = c₁ • h₂.vert B + horizontalVec hι.isHorizontalMap q e := by
  set x := c₂ • h₁.vert B - c₁ • h₂.vert B
  have hx (u : TangentSpace I q) : distributionLeviForm D (ι q) x
      ⟨_, hι.isHorizontalMap.mfderiv_mem q u⟩ = 0 := by
    have hinj := Submodule.ker_liftQ_eq_bot _ (lam q).toLinearMap (hlam q).ge (hlam q).le
    refine (LinearMap.ker_eq_bot.1 hinj) ?_
    rw [map_zero]
    change leviPairing ι lam hlam q x (horizontalVec hι.isHorizontalMap q u) = 0
    rw [leviPairing_swap, map_sub, map_smul, map_smul,
      h₁.leviPairing_horizontalVec_vert hι.isHorizontalMap,
      h₂.leviPairing_horizontalVec_vert hι.isHorizontalMap, smul_smul, smul_smul, mul_comm,
      sub_self, neg_zero]
  obtain ⟨e, he⟩ := hι.mem_range_mfderiv_of_distributionLeviForm_eq_zero hx
  refine ⟨e, ?_⟩
  rw [show horizontalVec hι.isHorizontalMap q e = x from Subtype.ext he, add_sub_cancel]

/-- **Symmetrized cross terms of two first-order models.** For first-order models `A₁` and `A₂`
with factors `c₁` and `c₂`, the Levi pairings of `A₁ u` with `A₂ v` and of `A₂ u` with `A₁ v`
add up to `c₁ + c₂` times the tautological pairing of `u = (a, B)` and `v = (a', B')`. -/
private theorem IsModel.cross [Nonempty M] (hι : IsLegendrianImmersion I D ι)
    (h₁ : IsModel ι lam hlam q A₁ c₁) (h₂ : IsModel ι lam hlam q A₂ c₂) (a a' : TangentSpace I q)
    (B B' : TangentSpace I q →L[ℝ] V q) :
    leviPairing ι lam hlam q ⟨_, h₁.mem a B⟩ ⟨_, h₂.mem a' B'⟩ +
        leviPairing ι lam hlam q ⟨_, h₂.mem a B⟩ ⟨_, h₁.mem a' B'⟩ =
      (c₁ + c₂) • (B' a - B a') := by
  have hh := hι.isHorizontalMap
  obtain ⟨e₁, he₁⟩ := h₁.exists_smul_vert_eq hι h₂ B
  obtain ⟨e₂, he₂⟩ := h₁.exists_smul_vert_eq hι h₂ B'
  have hdd := leviPairing_horizontalVec (lam := lam) (hlam := hlam) (q := q) hι
  have hdy₁ := h₁.leviPairing_horizontalVec_vert hh
  have hdy₂ := h₂.leviPairing_horizontalVec_vert hh
  have hyy₂ := h₂.leviPairing_vert hh
  -- The symmetric part of the correction `B' e₁ - B e₂` vanishes, by isotropy of `A₁`.
  have hsym : B' e₁ = B e₂ := by
    have h : leviPairing ι lam hlam q (c₂ • h₁.vert B) (c₂ • h₁.vert B') = 0 := by
      rw [map_smul, map_smul, LinearMap.smul_apply, h₁.leviPairing_vert hh, smul_zero, smul_zero]
    rw [he₁, he₂] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyy₂, hdy₂,
      hdd] at h
    rw [leviPairing_swap (h₂.vert B) (horizontalVec hh q e₂), hdy₂] at h
    have hc : c₁ * c₂ ≠ 0 := mul_ne_zero h₁.pos.ne' h₂.pos.ne'
    have h' : (c₁ * c₂) • (B' e₁ - B e₂) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 h').resolve_left hc)
  -- Hence the cross terms of the vertical parts cancel.
  have hT : leviPairing ι lam hlam q (h₁.vert B) (h₂.vert B') +
      leviPairing ι lam hlam q (h₂.vert B) (h₁.vert B') = 0 := by
    have h := congrArg (fun z ↦ leviPairing ι lam hlam q z (h₂.vert B')) he₁
    have h' := congrArg (fun z ↦ leviPairing ι lam hlam q (h₂.vert B) z) he₂
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyy₂, hdy₂] at h h'
    rw [leviPairing_swap (h₂.vert B) (horizontalVec hh q e₂), hdy₂] at h'
    have : c₂ • (leviPairing ι lam hlam q (h₁.vert B) (h₂.vert B') +
        leviPairing ι lam hlam q (h₂.vert B) (h₁.vert B')) = 0 := by
      linear_combination (norm := module) h + h' + c₂ • hsym
    exact (smul_eq_zero.1 this).resolve_left h₂.pos.ne'
  rw [h₁.split hh, h₂.split hh, h₂.split hh, h₁.split hh]
  simp only [map_add, LinearMap.add_apply, hdd, hdy₁, hdy₂, zero_add]
  rw [leviPairing_swap (h₁.vert B) (horizontalVec hh q a'),
    leviPairing_swap (h₂.vert B) (horizontalVec hh q a'), hdy₁, hdy₂]
  linear_combination (norm := module) hT

/-- A bilinear map `ℓ` with `ℓ (x k) (y l) + ℓ (x l) (y k) = (c k + c l) • s` for all `k` and `l`
sends the convex combinations of `x` and `y` with weights `ρ` to `(∑ k, ρ k * c k) • s`. -/
private theorem sum_smul_sum_of_add_eq {κ X Y Z : Type*} [Fintype κ] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (ℓ : X →ₗ[ℝ] Y →ₗ[ℝ] Z)
    {ρ c : κ → ℝ} (hρ1 : ∑ k, ρ k = 1) {x : κ → X} {y : κ → Y} {s : Z}
    (h : ∀ k l, ℓ (x k) (y l) + ℓ (x l) (y k) = (c k + c l) • s) :
    ℓ (∑ k, ρ k • x k) (∑ k, ρ k • y k) = (∑ k, ρ k * c k) • s := by
  have hX : ℓ (∑ k, ρ k • x k) (∑ k, ρ k • y k) = ∑ k, ∑ l, (ρ k * ρ l) • ℓ (x l) (y k) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
  have hX' : ℓ (∑ k, ρ k • x k) (∑ k, ρ k • y k) = ∑ k, ∑ l, (ρ k * ρ l) • ℓ (x k) (y l) := by
    rw [hX]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
  have hS : ∑ k, ∑ l, ρ k * ρ l * (c k + c l) = 2 * ∑ k, ρ k * c k := by
    have h1 (k : κ) : ∑ l, ρ k * ρ l * (c k + c l) =
        ρ k * c k * ∑ l, ρ l + ρ k * ∑ l, ρ l * c l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [h1, hρ1, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, one_mul]
    ring
  refine smul_right_injective Z (two_ne_zero (α := ℝ)) ?_
  simp only
  calc (2 : ℝ) • ℓ (∑ k, ρ k • x k) (∑ k, ρ k • y k)
      = ∑ k, ∑ l, (ρ k * ρ l) • (ℓ (x k) (y l) + ℓ (x l) (y k)) := by
        rw [two_smul]
        nth_rewrite 1 [hX']
        rw [hX, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_add_distrib]; simp only [smul_add]
    _ = ∑ k, ∑ l, (ρ k * ρ l * (c k + c l)) • s := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [h k l, smul_smul]
    _ = (2 : ℝ) • ((∑ k, ρ k * c k) • s) := by
        rw [smul_smul, ← hS, Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_smul]

/-- **First-order models form a convex set.** A convex combination of first-order models at `q`
is a first-order model at `q`, with the corresponding convex combination of the factors. -/
private theorem isModel_sum [Nonempty M] (hι : IsLegendrianImmersion I D ι) {κ : Type*}
    [Fintype κ] {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k) (hρ1 : ∑ k, ρ k = 1)
    {A : κ → TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q)}
    {c : κ → ℝ} (hA : ∀ k, IsModel ι lam hlam q (A k) (c k)) :
    IsModel ι lam hlam q (∑ k, ρ k • A k) (∑ k, ρ k * c k) where
  pos := by
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, ρ k ≠ 0 := by
      by_contra! h
      rw [Finset.sum_eq_zero h] at hρ1
      exact zero_ne_one hρ1
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hρ k) (hA k).pos.le)
      ⟨k, Finset.mem_univ k, mul_pos ((hρ k).lt_of_ne' hk) (hA k).pos⟩
  zero a := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, (hA _).zero,
      ← Finset.sum_smul, hρ1, one_smul]
  line w := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
      map_smul, (hA _).line]
    rw [Finset.sum_smul]
    simp only [mul_smul]
    rfl
  levi a a' B B' h h' := by
    have hx (u) (hu : (∑ k, ρ k • A k) u ∈ D (ι q)) (hk : ∀ k, A k u ∈ D (ι q)) :
        (⟨_, hu⟩ : D (ι q)) = ∑ k, ρ k • (⟨_, hk k⟩ : D (ι q)) := by
      refine Subtype.ext ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        Submodule.coe_sum, Submodule.coe_smul]
    rw [hx _ h (fun k ↦ (hA k).mem a B), hx _ h' (fun k ↦ (hA k).mem a' B')]
    exact sum_smul_sum_of_add_eq (leviPairing ι lam hlam q) hρ1
      fun k l ↦ IsModel.cross hι (hA k) (hA l) a a' B B'

/-- Every vector of the Cartan distribution at the zero jet over `q` is `(a, B)` for a tangent
vector `a` of the zero section and the vertical vector of a homomorphism `B : T_q Λ →L V q`. -/
private theorem exists_eq_zeroSectionTangentEquiv_symm
    {u : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)}
    (hu : u ∈ cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) :
    ∃ (a : TangentSpace I q) (B : TangentSpace I q →L[ℝ] V q),
      u = (Bundle.zeroSectionTangentEquiv (I := I) q).symm (a, ofDeriv I ℝ q B) := by
  set p := Bundle.zeroSectionTangentEquiv (I := I) q u
  have hp : u = (Bundle.zeroSectionTangentEquiv (I := I) q).symm (p.1, p.2) :=
    ((Bundle.zeroSectionTangentEquiv (I := I) q).symm_apply_apply u).symm
  rw [hp] at hu
  have hv := (zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff q p.1 p.2).1 hu
  obtain ⟨B, hB⟩ : p.2 ∈ LinearMap.range (ofDeriv I ℝ (V := V) q).toLinearMap := by
    rw [range_ofDeriv]
    exact hv
  exact ⟨p.1, B, hp.trans (by rw [← hB]; rfl)⟩

omit [FiniteDimensional ℝ F] [IsManifold J ∞ M] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] in
/-- Through `λ q` and the Cartan form, the map of contact lines induced by a linear map `A`
carrying the Cartan form to `c` times `λ q` is multiplication by `c`. -/
private theorem liftQ_mapQ (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hline : ∀ w, lam q (A w) = c • cartanForm I ℝ V
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w)
    (hAξ : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      (D (ι q)).comap A.toLinearMap)
    (x : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) ⧸
      cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) :
    (D (ι q)).liftQ (lam q).toLinearMap (hlam q).ge
        ((cartanDistribution I ℝ V _).mapQ (D (ι q)) A.toLinearMap hAξ.le x) =
      c • (cartanDistribution I ℝ V _).liftQ
        (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) :
          TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →ₗ[ℝ]
            V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q).proj)
        (cartanDistribution_def _).le x := by
  induction x using Submodule.Quotient.induction_on with
  | H w =>
    rw [Submodule.mapQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hline]
    rfl

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **First-order models from first-order data.** A linear map `A` extending `dι_q` along the zero
section, with `A⁻¹ D = ξ` for the Cartan distribution `ξ` at the zero jet, carrying the Levi form
of `ξ` to that of `D` through the induced map of contact lines, and carrying the Cartan form to `c`
times `λ q` with `c > 0`, is a first-order model. -/
private theorem isModel_of_map (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hc : 0 < c)
    (hAi : A.comp (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) q) = mfderiv I J ι q)
    (hline : ∀ w, lam q (A w) = c • cartanForm I ℝ V
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w)
    (hAξ : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      (D (ι q)).comap A.toLinearMap)
    (hAL : ∀ u v : cartanDistribution I ℝ V
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q),
      distributionLeviForm D (ι q) (A.toLinearMap.restrict hAξ.le u)
          (A.toLinearMap.restrict hAξ.le v) =
        (cartanDistribution I ℝ V _).mapQ (D (ι q)) A.toLinearMap hAξ.le
          (distributionLeviForm (cartanDistribution I ℝ V) _ u v)) :
    IsModel ι lam hlam q A c where
  pos := hc
  zero a := DFunLike.congr_fun hAi a
  line := hline
  levi a a' B B' _ _ := by
    have hL := congrArg ((D (ι q)).liftQ (lam q).toLinearMap (hlam q).ge)
      (hAL ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution q a B⟩
        ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution q a' B'⟩)
    rw [liftQ_mapQ hlam hline hAξ, liftQ_distributionLeviForm_cartanDistribution_zeroSection]
      at hL
    exact hL

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A first-order model is injective: a vector `(a, B)` in its kernel has `B = 0`, since `A`
pairs `dι e` with the image of the vertical vector of `B` to `c • B e`, and then `a = 0`, since `ι`
is an immersion. -/
private theorem IsModel.injective [Nonempty M] (hι : IsLegendrianImmersion I D ι)
    (hA : IsModel ι lam hlam q A c) : Injective A := by
  have hh := hι.isHorizontalMap
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hwξ : w ∈ cartanDistribution I ℝ V _ := by
    rw [mem_cartanDistribution_iff_cartanForm_eq_zero]
    have h := hA.line w
    rw [hw, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hA.pos.ne'
  obtain ⟨a, B, rfl⟩ := exists_eq_zeroSectionTangentEquiv_symm hwξ
  have h0 : (⟨_, hA.mem a B⟩ : D (ι q)) = 0 := Subtype.ext hw
  have hB : B = 0 := by
    ext e
    have := congrArg (leviPairing ι lam hlam q (horizontalVec hh q e)) h0
    rw [map_zero, hA.split hh, map_add, leviPairing_horizontalVec hι,
      hA.leviPairing_horizontalVec_vert hh, zero_add] at this
    exact (smul_eq_zero.1 this).resolve_left hA.pos.ne'
  subst hB
  have ha : mfderiv I J ι q a = 0 := by
    rw [hA.split hh, hA.vert_zero, add_zero] at h0
    exact congrArg Subtype.val h0
  obtain rfl : a = 0 := (hι.isImmersion.mfderiv_injective (by simp) q)
    (ha.trans (map_zero _).symm)
  simp

/-- **First-order data from first-order models.** A first-order model satisfies the hypotheses of
the neighbourhood theorem with prescribed first-order data: it extends `dι_q`, pulls `D` back to
the Cartan distribution, carries the Levi forms into each other, and is invertible. -/
private theorem IsModel.map [Nonempty M] (hι : IsLegendrianImmersion I D ι)
    (hA : IsModel ι lam hlam q A c) :
    A.comp (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) q) = mfderiv I J ι q ∧
      A.IsInvertible ∧
      ∃ hAξ : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
          (D (ι q)).comap A.toLinearMap,
        ∀ u v : cartanDistribution I ℝ V
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q),
          distributionLeviForm D (ι q) (A.toLinearMap.restrict hAξ.le u)
              (A.toLinearMap.restrict hAξ.le v) =
            (cartanDistribution I ℝ V _).mapQ (D (ι q)) A.toLinearMap hAξ.le
              (distributionLeviForm (cartanDistribution I ℝ V) _ u v) := by
  have hAξ : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      (D (ι q)).comap A.toLinearMap := by
    ext w
    rw [mem_cartanDistribution_iff_cartanForm_eq_zero, Submodule.mem_comap, ← hlam q,
      LinearMap.mem_ker]
    simp only [ContinuousLinearMap.coe_coe]
    rw [hA.line]
    exact (smul_eq_zero_iff_right hA.pos.ne').symm
  refine ⟨ContinuousLinearMap.ext hA.zero, ?_, hAξ, fun u v ↦ ?_⟩
  · -- `A` is injective, and the dimensions agree.
    have hinj := hA.injective hι
    have : FiniteDimensional ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) :=
      inferInstanceAs (FiniteDimensional ℝ (E × (ℝ × (E →L[ℝ] ℝ))))
    have : FiniteDimensional ℝ (TangentSpace J (ι q)) := inferInstanceAs (FiniteDimensional ℝ F)
    have hdim : finrank ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) =
        finrank ℝ (TangentSpace J (ι q)) := by
      change finrank ℝ (E × (ℝ × (E →L[ℝ] ℝ))) = finrank ℝ F
      rw [← hι.two_mul_finrank_add_one, finrank_prod, finrank_prod, Module.finrank_self,
        ContinuousLinearMap.dual_finrank_eq]
      ring
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := A.toLinearMap)).1 hinj
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  · -- Compare both sides through the injective map of contact lines induced by `λ q`.
    obtain ⟨a, B, hu⟩ := exists_eq_zeroSectionTangentEquiv_symm u.property
    obtain ⟨a', B', hv⟩ := exists_eq_zeroSectionTangentEquiv_symm v.property
    have hinj := Submodule.ker_liftQ_eq_bot _ (lam q).toLinearMap (hlam q).ge (hlam q).le
    refine LinearMap.ker_eq_bot.1 hinj ?_
    obtain rfl : u = ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution q a B⟩ :=
      Subtype.ext hu
    obtain rfl : v = ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution q a' B'⟩ :=
      Subtype.ext hv
    rw [liftQ_mapQ hlam hA.line hAξ, liftQ_distributionLeviForm_cartanDistribution_zeroSection]
    exact hA.levi a a' B B' _ _

end Model

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-! ### Local first-order models -/

omit [IsManifold I ∞ Λ] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A Legendrian immersion restricted to an open subset of its source is a Legendrian immersion. -/
private theorem isLegendrianImmersion_comp_subtypeVal {F' G' N : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
    {K : ModelWithCorners ℝ F' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold K 2 N]
    {ξ : Π x : N, Submodule ℝ (TangentSpace K x)} {f : Λ → N}
    (hf : IsLegendrianImmersion I ξ f) (U : TopologicalSpace.Opens Λ)
    (hU : Manifold.IsImmersion I K ∞ (f ∘ Subtype.val : U → N)) :
    IsLegendrianImmersion I ξ (f ∘ Subtype.val : U → N) where
  isContactDistribution := hf.isContactDistribution
  isImmersion := hU
  isHorizontalMap := isHorizontalMap_iff.2 fun y v ↦ by
    rw [Manifold.mfderiv_comp_subtype_val_apply]
    exact hf.isHorizontalMap.mfderiv_mem _ v
  two_mul_finrank_add_one := hf.two_mul_finrank_add_one

/-- Two partial diffeomorphisms out of the same manifold `P`, carrying a distribution of `P` onto
distributions `ξ₁` and `ξ₂`, give a transition `φ₂ ∘ φ₁⁻¹` carrying `ξ₁` onto `ξ₂`. -/
private theorem map_mfderiv_symm_trans {EP HP P E₁ H₁ N₁ E₂ H₂ N₂ : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {K₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {K₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    {ξP : Π y : P, Submodule ℝ (TangentSpace IP y)} {ξ₁ : Π x : N₁, Submodule ℝ (TangentSpace K₁ x)}
    {ξ₂ : Π x : N₂, Submodule ℝ (TangentSpace K₂ x)}
    (φ₁ : PartialDiffeomorph IP K₁ P N₁ ∞) (φ₂ : PartialDiffeomorph IP K₂ P N₂ ∞)
    (h₁ : ∀ y ∈ φ₁.source, ξP y = (ξ₁ (φ₁ y)).comap (mfderiv IP K₁ φ₁ y).toLinearMap)
    (h₂ : ∀ y ∈ φ₂.source, ξP y = (ξ₂ (φ₂ y)).comap (mfderiv IP K₂ φ₂ y).toLinearMap)
    {x : N₁} (hx : x ∈ (φ₁.symm.trans φ₂).source) :
    (ξ₁ x).map (mfderiv K₁ K₂ (φ₁.symm.trans φ₂) x).toLinearMap =
      ξ₂ ((φ₁.symm.trans φ₂) x) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [PartialDiffeomorph.trans_source] at hx
  obtain ⟨hx₁, hx₂⟩ := hx
  change x ∈ φ₁.target at hx₁
  obtain ⟨y, hy₁, rfl⟩ : ∃ y ∈ φ₁.source, φ₁ y = x :=
    ⟨φ₁.symm x, φ₁.map_target hx₁, φ₁.right_inv hx₁⟩
  have hy₂ : y ∈ φ₂.source := by
    have hx₂' : φ₁.symm (φ₁ y) ∈ φ₂.source := hx₂
    rwa [show φ₁.symm (φ₁ y) = y from φ₁.left_inv hy₁] at hx₂'
  have hΦ : (φ₁.symm.trans φ₂) (φ₁ y) = φ₂ y := congrArg φ₂ (φ₁.left_inv hy₁)
  have hK : ξ₁ (φ₁ y) = (ξP y).map (mfderiv IP K₁ φ₁ y).toLinearMap := by
    rw [h₁ y hy₁, Submodule.map_comap_eq_of_surjective
      (φ₁.isInvertible_mfderiv hn hy₁).surjective]
  have hD : ξ₂ (φ₂ y) = (ξP y).map (mfderiv IP K₂ φ₂ y).toLinearMap := by
    rw [h₂ y hy₂, Submodule.map_comap_eq_of_surjective
      (φ₂.isInvertible_mfderiv hn hy₂).surjective]
  have hcomp : (mfderiv K₁ K₂ (φ₁.symm.trans φ₂) (φ₁ y)).toLinearMap ∘ₗ
      (mfderiv IP K₁ φ₁ y).toLinearMap = (mfderiv IP K₂ φ₂ y).toLinearMap :=
    LinearMap.ext fun v ↦ φ₁.mfderiv_symm_trans_apply_mfderiv_apply φ₂ hn hy₁ hy₂ v
  rw [hK, ← Submodule.map_comp, hcomp]
  exact hD.symm.trans (hΦ ▸ rfl)

variable [J.Boundaryless]

/-- `ι` restricted to an open subset `W` of `Λ`. -/
private abbrev restrictOpens (ι : SmoothEmbedding I J ∞ Λ M) (W : TopologicalSpace.Opens Λ) :
    SmoothEmbedding I J ∞ W M :=
  ⟨⟨ι ∘ Subtype.val, (ι.isSmoothEmbedding.comp_subtypeVal W).contMDiff⟩,
    ι.isSmoothEmbedding.comp_subtypeVal W⟩

/-- The zero section of `J¹V` over an open subset `W` of `Λ`. -/
private abbrev zeroSectionOpens (W : TopologicalSpace.Opens Λ) :
    SmoothEmbedding I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞ W
      (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) :=
  ⟨⟨zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) ∘ Subtype.val,
      ((_root_.Bundle.isSmoothEmbedding_zeroSection (I := I) (n := ∞) (F := ℝ × (E →L[ℝ] ℝ))
        (FirstJetBundle I ℝ V) (by simp)).comp_subtypeVal W).contMDiff⟩,
    (_root_.Bundle.isSmoothEmbedding_zeroSection (I := I) (n := ∞) (F := ℝ × (E →L[ℝ] ℝ))
      (FirstJetBundle I ℝ V) (by simp)).comp_subtypeVal W⟩

/-- The zero of the one-jet space `T^* W × ℝ` over `p`. -/
private abbrev oneJetZero {W : TopologicalSpace.Opens Λ} (p : W) : CotangentBundle I W × ℝ :=
  (zeroSection (E →L[ℝ] ℝ) (fun x : W ↦ TangentSpace I x →L[ℝ] ℝ) p, 0)

omit [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul ℝ (V q)]
  [ContMDiffVectorBundle ∞ ℝ V I] in
/-- **The Legendrian chart of `ι` over a trivializing open set.** Over an open set `W` on which the
trivialization of `V` at `q₀` is defined, `λ` read in that trivialization trivializes the contact
line along `ι`, so the Legendrian neighbourhood theorem with trivial contact line gives a chart
from the one-jet space of `W`. -/
private theorem exists_chart_restrictOpens [T2Space M] [SecondCountableTopology M]
    (hD : IsContactDistribution J ∞ D) (ι : SmoothEmbedding I J ∞ Λ M)
    (hι : IsLegendrianImmersion I D ι) {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q)) {q₀ : Λ}
    (hlamc : ContinuousOn (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet)
    (W : TopologicalSpace.Opens Λ) [Nonempty W]
    (hW : (W : Set Λ) ⊆ (trivializationAt ℝ V q₀).baseSet) :
    ∃ φ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J
        (CotangentBundle I W × ℝ) M ∞,
      (∀ p, oneJetZero p ∈ φ.source) ∧ (∀ p : W, φ (oneJetZero p) = ι p) ∧
      (∀ x ∈ φ.source, (CotangentBundle.liouvilleForm I W).contactization.kerDistribution x =
        (D (φ x)).comap (mfderiv _ J φ x).toLinearMap) ∧
      ∀ p : W, ∃ c : ℝ, 0 < c ∧ ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
        (lam p (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ (oneJetZero p) w)) =
          c * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w] := by
  set e := trivializationAt ℝ V q₀
  have hι' : IsLegendrianImmersion I D (restrictOpens ι W) :=
    isLegendrianImmersion_comp_subtypeVal hι W (ι.isSmoothEmbedding.comp_subtypeVal W).isImmersion
  let σ : Π p : W, TangentSpace J (restrictOpens ι W p) →L[ℝ] ℝ := fun p ↦
    e.continuousLinearMapAt ℝ (p : Λ) ∘L lam p
  have hσ : Continuous fun p : W ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (restrictOpens ι W p) (σ p) :=
    continuous_iff_continuousAt.2 fun p ↦
      (hlamc.continuousAt (e.open_baseSet.mem_nhds (hW p.property))).comp
        continuous_subtypeVal.continuousAt
  have hσ0 (p : W) : σ p ≠ 0 := by
    intro h
    refine hι.isContactDistribution.ne_top (ι p) ?_
    rw [← hlam p, LinearMap.ker_eq_top]
    ext w
    have hw : e.continuousLinearMapAt ℝ (p : Λ) (lam p w) = 0 := DFunLike.congr_fun h w
    exact (e.symmL_continuousLinearMapAt (R := ℝ) (hW p.property) (lam p w)).symm.trans
      ((congrArg (e.symmL ℝ (p : Λ)) hw).trans (map_zero _))
  have hσD (p : W) : σ p ∈ CotangentBundle.annihilatorSpace J D (restrictOpens ι W p) := by
    refine CotangentBundle.mem_annihilatorSpace_iff.2 fun v hv ↦ ?_
    change v ∈ D (ι p) at hv
    rw [← hlam p, LinearMap.mem_ker] at hv
    rw [ContinuousLinearMap.comp_apply, show lam p v = 0 from hv, map_zero]
  exact (restrictOpens ι W).exists_partialDiffeomorph_kerDistribution_eq_contactization hD hι' hσ
    hσ0 hσD

omit [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul ℝ (V q)] [FiniteDimensional ℝ E]
  [I.Boundaryless] in
/-- Along the zero section of `J¹V`, the differential of the value coordinate in the trivialization
at `q₀` is the Cartan form read in that trivialization. -/
private theorem mvfderiv_value_zeroSection {q₀ q : Λ} (hq : q ∈ baseSet (H := H) ℝ V q₀)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) :
    mvfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (fun z ↦ (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀ z).2.1)
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) v =
      (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q
        (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) v) := by
  have h := continuousLinearMapAt_cartanForm (I := I) (V := V) (b₀ := q₀)
    (j := zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) hq v
  have h0 : (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)).2 = 0 := by
    rw [Trivialization.zeroSection (R := ℝ) _ (by rw [baseSet_trivializationAt]; exact hq)]
  rw [h0, Prod.snd_zero, zero_apply, sub_zero] at h
  exact h.symm

omit [∀ q, IsTopologicalAddGroup (V q)] [∀ q, ContinuousSMul ℝ (V q)] in
/-- **The Legendrian chart of the zero section of `J¹V` over a first-jet chart domain.** Over an
open set `W` inside the first-jet chart domain at `q₀`, the differential of the value coordinate
trivializes the contact line of `J¹V` along the zero section, so the Legendrian neighbourhood
theorem with trivial contact line gives a chart from the one-jet space of `W`. -/
private theorem exists_chart_zeroSectionOpens [T2Space Λ] [SecondCountableTopology Λ] {q₀ : Λ}
    (W : TopologicalSpace.Opens Λ) [Nonempty W] (hW : (W : Set Λ) ⊆ baseSet (H := H) ℝ V q₀) :
    ∃ φ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (CotangentBundle I W × ℝ) (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ∞,
      (∀ p, oneJetZero p ∈ φ.source) ∧
      (∀ p : W, φ (oneJetZero p) = zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p) ∧
      (∀ x ∈ φ.source, (CotangentBundle.liouvilleForm I W).contactization.kerDistribution x =
        (cartanDistribution I ℝ V (φ x)).comap (mfderiv _ _ φ x).toLinearMap) ∧
      ∀ p : W, ∃ c : ℝ, 0 < c ∧ ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
        (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)
          (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) φ
            (oneJetZero p) w)) =
          c * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w] := by
  set e := trivializationAt ℝ V q₀
  have heW (p : W) : (p : Λ) ∈ e.baseSet := ((mem_baseSet_iff ℝ V).1 (hW p.property)).1
  have hζ : IsLegendrianImmersion I (cartanDistribution I ℝ V) (zeroSectionOpens (V := V) W) :=
    isLegendrianImmersion_comp_subtypeVal
      (isLegendrianEmbedding_zeroSection (I := I) (V := V)).toIsLegendrianImmersion W
      (zeroSectionOpens (V := V) W).isImmersion
  -- The differential of the value coordinate trivializes the contact line along the zero section.
  let f₀ : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) → ℝ := fun z ↦
    (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀ z).2.1
  let σ : Π p : W, TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSectionOpens (V := V) W p) →L[ℝ] ℝ := fun p ↦
    mvfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) f₀ (zeroSectionOpens W p)
  have hσθ (p : W) := mvfderiv_value_zeroSection (I := I) (V := V) (hW p.property)
  have hσ : Continuous fun p : W ↦ TotalSpace.mk' ((E × (ℝ × (E →L[ℝ] ℝ))) →L[ℝ] ℝ)
      (E := fun x : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) ↦
        TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) x →L[ℝ] ℝ) (zeroSectionOpens W p) (σ p) := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    have hmem : zeroSectionOpens (V := V) W p ∈
        (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q₀).source := by
      rw [Trivialization.mem_source, baseSet_trivializationAt]
      exact hW p.property
    have hf₀ : ContMDiffAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 𝓘(ℝ) ∞ f₀ (zeroSectionOpens W p) :=
      ((ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp _
        contMDiffAt_snd).comp _ ((trivializationAt _ _ q₀).contMDiffAt hmem)
    exact (ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv (n := 0)
      (hf₀.of_le (by simp))).continuousAt.comp
        (zeroSectionOpens (V := V) W).contMDiff.continuous.continuousAt
  have hσ0 (p : W) :
      σ p ≠ (0 : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (zeroSectionOpens W p) →L[ℝ] ℝ) := by
    intro h
    obtain ⟨v, hv⟩ := cartanForm_surjective (I := I) (V := V)
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p) (e.symmL ℝ (p : Λ) 1)
    have h0 : σ p v = 0 := DFunLike.congr_fun h v
    have := (hσθ p v).symm.trans h0
    rw [hv, e.continuousLinearMapAt_symmL (R := ℝ) (heW p)] at this
    exact one_ne_zero this
  have hσD (p : W) : σ p ∈ CotangentBundle.annihilatorSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (cartanDistribution I ℝ V) (zeroSectionOpens W p) := by
    refine CotangentBundle.mem_annihilatorSpace_iff.2 fun v hv ↦ ?_
    exact (hσθ p v).trans ((congrArg (e.continuousLinearMapAt ℝ (p : Λ))
      ((mem_cartanDistribution_iff_cartanForm_eq_zero (I := I) (F := ℝ) (V := V)).1 hv)).trans
        (map_zero _))
  obtain ⟨φ, hs, hv, hk, hc⟩ :=
    (zeroSectionOpens (V := V) W).exists_partialDiffeomorph_kerDistribution_eq_contactization
    (isContactDistribution_cartanDistribution (I := I) (V := V)) hζ hσ hσ0 hσD
  refine ⟨φ, hs, hv, hk, fun p ↦ ?_⟩
  obtain ⟨c, hc0, hce⟩ := hc p
  exact ⟨c, hc0, fun w ↦ (hσθ p _).symm.trans (hce w)⟩

omit [J.Boundaryless] in
/-- **First-order models from partial contactomorphisms.** If a partial diffeomorphism `Φ` from
`J¹V` to `M` carries the Cartan distribution onto `D` on its source, sends the zero jet over `q` to
`ι q`, extends `dι_q` along the zero section there, and carries the Cartan form at the zero jet to
`c > 0` times `λ q`, then its differential at the zero jet over `q` is a first-order model. -/
private theorem isModel_mfderiv (hD : IsContactDistribution J ∞ D) {ι : Λ → M}
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
      (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞)
    (hΦC : ∀ x ∈ Φ.source, (cartanDistribution I ℝ V x).map
      (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ x).toLinearMap = D (Φ x))
    {q : Λ} (hq : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q ∈ Φ.source)
    (hΦq : Φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) = ι q)
    (hAi : (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)).comp
        (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) q) = mfderiv I J ι q)
    {c : ℝ} (hc : 0 < c)
    (hline : ∀ w, lam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) =
        c • cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) w) :
    IsModel ι lam hlam q (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) c := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let Aq : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q) :=
    mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)
  have hAξ : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
      (D (ι q)).comap Aq.toLinearMap := by
    ext w
    rw [mem_cartanDistribution_iff_cartanForm_eq_zero, Submodule.mem_comap, ← hlam q,
      LinearMap.mem_ker]
    change _ ↔ lam q (Aq w) = 0
    rw [show lam q (Aq w) = _ from hline w]
    exact (smul_eq_zero_iff_right hc.ne').symm
  have hcomap {x} (hx : x ∈ Φ.source) : cartanDistribution I ℝ V x =
      (D (Φ x)).comap (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ x).toLinearMap := by
    rw [← hΦC x hx, Submodule.comap_map_eq_of_injective (Φ.isInvertible_mfderiv hn hx).injective]
  -- The differential of `Φ` preserves Levi forms, read at the point `y = Φ (0_q) = ι q`.
  have key : ∀ y : M, Φ (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) = y →
      ∀ (hy : cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) =
          (D y).comap Aq.toLinearMap)
        (u v : cartanDistribution I ℝ V
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)),
        distributionLeviForm D y (Aq.toLinearMap.restrict hy.le u)
            (Aq.toLinearMap.restrict hy.le v) =
          (cartanDistribution I ℝ V _).mapQ (D y) Aq.toLinearMap hy.le
            (distributionLeviForm (cartanDistribution I ℝ V) _ u v) := by
    rintro y rfl hy u v
    refine distributionLeviForm_restrict_mfderiv
      (isContactDistribution_cartanDistribution (I := I) (V := V) (n := 1)).isContMDiffDistribution
      (hD.of_le (m := 1) (by simp)).isContMDiffDistribution
      ((Φ.contMDiffOn _ hq).contMDiffAt (Φ.open_source.mem_nhds hq)) (by simp)
      (Φ.isInvertible_mfderiv hn hq) _ ?_ u v
    filter_upwards [Φ.open_source.mem_nhds hq] with x hx w hw
    rw [hcomap hx, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      (Φ.isInvertible_mfderiv hn hx).self_apply_inverse]
    exact hw
  exact isModel_of_map hlam hc hAi hline hAξ (key (ι q) hΦq hAξ)

omit [FiniteDimensional ℝ F] [IsManifold J ∞ M] [∀ q, IsTopologicalAddGroup (V q)]
  [∀ q, ContinuousSMul ℝ (V q)] [FiniteDimensional ℝ E] [I.Boundaryless] [J.Boundaryless] in
/-- The transition `φ₂ ∘ φ₁⁻¹` between Legendrian charts from the one-jet space of `W`, of the
zero section of `J¹V` and of `ι`, carries the Cartan form at the zero jet to a positive multiple of
`λ`, if the charts carry `dz - λ` to positive multiples of the trivializations of the contact
lines given by the Cartan form and by `λ`. -/
private theorem lam_mfderiv_symm_trans {q₀ : Λ} {W : TopologicalSpace.Opens Λ}
    (hW : (W : Set Λ) ⊆ (trivializationAt ℝ V q₀).baseSet) {ι : Λ → M}
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    {φ₁ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (CotangentBundle I W × ℝ) (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ∞}
    {φ₂ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J
      (CotangentBundle I W × ℝ) M ∞} {p : W} (hs₁ : oneJetZero p ∈ φ₁.source)
    (hs₂ : oneJetZero p ∈ φ₂.source)
    (hv₁ : φ₁ (oneJetZero p) = zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₁e : ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
      (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)
        (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) φ₁
          (oneJetZero p) w)) =
        c₁ * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w])
    (hc₂e : ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
      (lam p (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ₂ (oneJetZero p) w)) =
        c₂ * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w])
    (w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)) :
    lam p (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J (φ₁.symm.trans φ₂)
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p) w) =
      (c₂ / c₁) • cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p) w := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set e := trivializationAt ℝ V q₀
  obtain ⟨w', rfl⟩ := (φ₁.isInvertible_mfderiv hn hs₁).surjective w
  -- The transition carries `dφ₁ w'` to `dφ₂ w'`, at the point `φ₁ (0_p, 0) = 0_p`.
  have key : ∀ x, φ₁ (oneJetZero p) = x →
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J (φ₁.symm.trans φ₂) x
        (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) φ₁
          (oneJetZero p) w') =
        mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ₂ (oneJetZero p) w' := by
    rintro x rfl
    exact φ₁.mfderiv_symm_trans_apply_mfderiv_apply φ₂ hn hs₁ hs₂ w'
  rw [key _ hv₁]
  have alg : ∀ (a b : V p) (r : ℝ), e.continuousLinearMapAt ℝ (p : Λ) a = c₂ * r →
      e.continuousLinearMapAt ℝ (p : Λ) b = c₁ * r → a = (c₂ / c₁) • b := by
    intro a b r ha hb
    refine sub_eq_zero.1 ?_
    rw [← e.symmL_continuousLinearMapAt (R := ℝ) (hW p.property) (a - _), map_sub, map_smul, ha,
      hb, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ c₂ hc₁.ne', sub_self, map_zero]
  exact alg _ _ _ (hc₂e w') (hc₁e w')

/-- **Smooth local first-order models from two Legendrian charts.** For Legendrian charts `φ₁` and
`φ₂` from the one-jet space of a first-jet chart domain `W`, of the zero section of `J¹V` and of
`ι` over `W`, the differential of `φ₂ ∘ φ₁⁻¹` along the zero section is a first-order model at
every point of `W` and is smooth in tangent coordinates there. -/
private theorem isModel_mfderiv_symm_trans [T2Space M] [SecondCountableTopology M] [T2Space Λ]
    [SecondCountableTopology Λ] (hD : IsContactDistribution J ∞ D) (ι : SmoothEmbedding I J ∞ Λ M)
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q)) {q₀ : Λ}
    {W : TopologicalSpace.Opens Λ} [Nonempty W] (hW : (W : Set Λ) ⊆ baseSet (H := H) ℝ V q₀)
    {φ₁ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      (CotangentBundle I W × ℝ) (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ∞}
    {φ₂ : PartialDiffeomorph ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J
      (CotangentBundle I W × ℝ) M ∞}
    (hs₁ : ∀ p, oneJetZero p ∈ φ₁.source) (hs₂ : ∀ p, oneJetZero p ∈ φ₂.source)
    (hv₁ : ∀ p : W, φ₁ (oneJetZero p) = zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)
    (hv₂ : ∀ p : W, φ₂ (oneJetZero p) = ι p)
    (hk₁ : ∀ x ∈ φ₁.source, (CotangentBundle.liouvilleForm I W).contactization.kerDistribution x =
      (cartanDistribution I ℝ V (φ₁ x)).comap (mfderiv _ _ φ₁ x).toLinearMap)
    (hk₂ : ∀ x ∈ φ₂.source, (CotangentBundle.liouvilleForm I W).contactization.kerDistribution x =
      (D (φ₂ x)).comap (mfderiv _ J φ₂ x).toLinearMap)
    (hc₁ : ∀ p : W, ∃ c : ℝ, 0 < c ∧ ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
      (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)
        (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) φ₁
          (oneJetZero p) w)) =
        c * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w])
    (hc₂ : ∀ p : W, ∃ c : ℝ, 0 < c ∧ ∀ w, (trivializationAt ℝ V q₀).continuousLinearMapAt ℝ (p : Λ)
      (lam p (mfderiv ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ)) J φ₂ (oneJetZero p) w)) =
        c * (CotangentBundle.liouvilleForm I W).contactization.val (oneJetZero p) ![w])
    (p : W) :
    ContMDiffAt I 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ)) →L[ℝ] F) ∞
        (inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι
          (fun q ↦ mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J (φ₁.symm.trans φ₂)
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) p) p ∧
      ∃ c, IsModel ι lam hlam p (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J (φ₁.symm.trans φ₂)
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)) c := by
  set Φ := φ₁.symm.trans φ₂
  have hsymm (p : W) : φ₁.symm (zeroSectionOpens (V := V) W p) = oneJetZero p := by
    rw [show zeroSectionOpens (V := V) W p = _ from (hv₁ p).symm]
    exact φ₁.left_inv (hs₁ p)
  have hmem (p : W) : zeroSectionOpens (V := V) W p ∈ Φ.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · change zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p ∈ φ₁.target
      rw [← hv₁ p]
      exact φ₁.map_source (hs₁ p)
    · rw [Set.mem_preimage, hsymm]
      exact hs₂ p
  have hΦζ (p : W) : Φ (zeroSectionOpens (V := V) W p) = restrictOpens ι W p := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hsymm, hv₂]
    rfl
  -- The differential of `Φ` along the zero section is smooth in tangent coordinates.
  obtain ⟨-, -, hA, -, hAi⟩ :=
    ((zeroSectionOpens (V := V) W).exists_partialDiffeomorph_mfderiv_eq_iff
    (g := restrictOpens ι W)
    (A := fun p ↦ mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ (zeroSectionOpens W p))).1
    ⟨Φ, range_subset_iff.2 hmem, hΦζ, fun _ ↦ rfl⟩
  refine ⟨(contMDiffAt_subtype_iff (U := W) (x := p)
    (f := inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι
      (fun q ↦ mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q)) p)).1 (hA p), ?_⟩
  -- `Φ` extends `ι` along the zero section.
  have hAi' : (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p)).comp
        (mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) p) = mfderiv I J ι p := by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    have e₁ : mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (zeroSectionOpens (V := V) W) p a =
        mfderiv I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) p a :=
      Manifold.mfderiv_comp_subtype_val_apply
        (f := zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) (x := p) a
    have e₂ : mfderiv I J (restrictOpens ι W) p a = mfderiv I J ι p a :=
      Manifold.mfderiv_comp_subtype_val_apply (f := ι) (x := p) a
    exact (congrArg (fun v ↦ mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J Φ
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) p) v) e₁.symm).trans
        ((DFunLike.congr_fun (hAi p) a).trans e₂)
  obtain ⟨c₁, hc₁pos, hc₁e⟩ := hc₁ p
  obtain ⟨c₂, hc₂pos, hc₂e⟩ := hc₂ p
  exact ⟨c₂ / c₁, isModel_mfderiv hD hlam Φ (fun x hx ↦ map_mfderiv_symm_trans φ₁ φ₂ hk₁ hk₂ hx)
    (hmem p) (hΦζ p) hAi' (div_pos hc₂pos hc₁pos)
    (lam_mfderiv_symm_trans (fun _ hq ↦ ((mem_baseSet_iff ℝ V).1 (hW hq)).1) (hs₁ p) (hs₂ p)
      (hv₁ p) hc₁pos hc₁e hc₂e)⟩

/-- **Local first-order models.** Near every point of `Λ`, over the domain of a first-jet chart,
where `V` is trivial, there is a smoothly varying family of first-order models: the differential
along the zero section of the transition between the Legendrian charts of the zero section of
`J¹V` and of `ι` given by the neighbourhood theorem with trivial contact line. -/
private theorem exists_isModel_nhds [T2Space M] [SecondCountableTopology M] [T2Space Λ]
    [SecondCountableTopology Λ] (hD : IsContactDistribution J ∞ D) (ι : SmoothEmbedding I J ∞ Λ M)
    (hι : IsLegendrianImmersion I D ι) {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hlamc : ∀ q₀, ContinuousOn (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet)
    (q₀ : Λ) :
    ∃ U : Set Λ, IsOpen U ∧ q₀ ∈ U ∧
      ∃ A : Π q, TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q),
        ∀ q ∈ U, ContMDiffAt I 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ)) →L[ℝ] F) ∞
            (inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι A q) q ∧
          ∃ c, IsModel ι lam hlam q (A q) c := by
  let W : TopologicalSpace.Opens Λ := ⟨baseSet (H := H) ℝ V q₀, isOpen_baseSet ℝ V q₀⟩
  have hq₀ : q₀ ∈ W := mem_baseSet_self ℝ V q₀
  have : Nonempty W := ⟨⟨q₀, hq₀⟩⟩
  obtain ⟨φ₂, hs₂, hv₂, hk₂, hc₂⟩ := exists_chart_restrictOpens hD ι hι hlam (hlamc q₀) W
    fun _ hq ↦ ((mem_baseSet_iff ℝ V).1 hq).1
  obtain ⟨φ₁, hs₁, hv₁, hk₁, hc₁⟩ :=
    exists_chart_zeroSectionOpens (I := I) (V := V) (q₀ := q₀) W le_rfl
  exact ⟨W, W.isOpen, hq₀, _, fun q hq ↦ isModel_mfderiv_symm_trans hD ι hlam le_rfl hs₁ hs₂ hv₁
    hv₂ hk₁ hk₂ hc₁ hc₂ ⟨q, hq⟩⟩

/-! ### Gluing first-order models -/

/-- **A smooth family of first-order models.** Local smooth families of first-order models glue,
by a smooth partition of unity, since first-order models form a convex set at each point. -/
private theorem exists_isModel [T2Space M] [SecondCountableTopology M] [Nonempty Λ] [T2Space Λ]
    [SecondCountableTopology Λ] [SigmaCompactSpace Λ] (hD : IsContactDistribution J ∞ D)
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I D ι)
    {lam : Π q, TangentSpace J (ι q) →L[ℝ] V q}
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hlamc : ∀ q₀, ContinuousOn (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet) :
    ∃ A : Π q, TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) q) →L[ℝ] TangentSpace J (ι q),
      (∀ q, ContMDiffAt I 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ)) →L[ℝ] F) ∞
          (inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
            (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι A q) q) ∧
        ∀ q, ∃ c, IsModel ι lam hlam q (A q) c := by
  have : Nonempty M := ⟨ι (Classical.arbitrary Λ)⟩
  choose U hUo hqU A hA using fun q₀ ↦ exists_isModel_nhds hD ι hι hlam hlamc q₀
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hUo
    fun q _ ↦ mem_iUnion.2 ⟨q, hqU q⟩
  refine ⟨fun q ↦ ∑ k ∈ f.finsupport q, f k q • A k q, fun q₀ ↦ ?_, fun q ↦ ?_⟩
  · -- In tangent coordinates the glued family is the locally finite sum of the local families.
    have hsum (q : Λ) : inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι
          (fun q ↦ ∑ k ∈ f.finsupport q, f k q • A k q) q₀ q =
        ∑ᶠ k, f k q • inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι (A k) q₀ q := by
      rw [← f.sum_finsupport_smul_eq_finsum]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, map_sum, map_smul]
    rw [show (inTangentCoordinates (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ι
          (fun q ↦ ∑ k ∈ f.finsupport q, f k q • A k q) q₀) = _ from funext hsum]
    exact f.contMDiffAt_finsum (n := ⊤) fun k hk ↦ (hA k q₀ (hf k hk)).1
  · -- At each point the glued model is a convex combination of first-order models.
    have hval (k : f.finsupport q) : ∃ c, IsModel ι lam hlam q (A k q) c := by
      refine (hA k q (hf k (subset_tsupport _ ?_))).2
      exact (f.mem_finsupport q).1 k.property
    choose c hc using hval
    refine ⟨∑ k : f.finsupport q, f k q * c k, ?_⟩
    change IsModel ι lam hlam q (∑ k ∈ f.finsupport q, f k q • A k q) _
    rw [← Finset.sum_coe_sort (f.finsupport q)]
    exact isModel_sum hι (fun k : f.finsupport q ↦ f.nonneg k q)
      ((Finset.sum_coe_sort (f.finsupport q) fun k ↦ f k q).trans
        (f.sum_finsupport (x₀ := q) (Set.mem_univ q))) hc

/-! ### The neighbourhood theorem -/

/-- **The Legendrian neighbourhood theorem for contact structures, modelled on first jets of a line
bundle.** Let `D` be a contact structure on a Hausdorff second-countable manifold `M` of dimension
`2 n + 1`, given by its hyperplanes alone, and let `ι : Λ → M` be a smooth embedding of a nonempty
`n`-manifold which is Legendrian for `D`. Let `V` be a smooth real line bundle over `Λ`
identified with the contact line `TM ⧸ D` along `ι`: `λ q : T_(ι q) M →L V q` is a linear map with
kernel `D (ι q)`, depending continuously on `q` in the preferred local frames of `V`. Then there
is a partial diffeomorphism `φ` from the total space of the first-jet bundle `J¹V` to `M`, whose
source contains the zero section, with `φ (0_q) = ι q` for every `q`, whose differential carries
the Cartan contact structure of `J¹V` onto `D` at every point of its source. The contact line `V`,
and so `TM ⧸ D` along `Λ`, may be a nontrivial line bundle. Neither compactness of `Λ` nor
closedness of `ι(Λ)` is needed. -/
theorem exists_partialDiffeomorph_map_mfderiv_cartanDistribution_eq [T2Space M]
    [SecondCountableTopology M] [Nonempty Λ] (hD : IsContactDistribution J ∞ D)
    (ι : SmoothEmbedding I J ∞ Λ M) (hι : IsLegendrianImmersion I D ι)
    (lam : Π q, TangentSpace J (ι q) →L[ℝ] V q)
    (hlam : ∀ q, LinearMap.ker (lam q).toLinearMap = D (ι q))
    (hlamc : ∀ q₀, ContinuousOn (fun q ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace J x →L[ℝ] ℝ) (ι q)
      ((trivializationAt ℝ V q₀).continuousLinearMapAt ℝ q ∘L lam q))
      (trivializationAt ℝ V q₀).baseSet) :
    ∃ φ : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J
        (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) M ∞,
      range (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) ⊆ φ.source ∧
        ⇑φ ∘ zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) = ι ∧
        ∀ x ∈ φ.source, (cartanDistribution I ℝ V x).map
          (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) J φ x).toLinearMap = D (φ x) := by
  have : T2Space Λ := ι.isEmbedding.t2Space
  have : SecondCountableTopology Λ := ι.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace Λ := ChartedSpace.locallyCompactSpace H Λ
  have : Nonempty M := ⟨ι (Classical.arbitrary Λ)⟩
  obtain ⟨A, hAs, hAm⟩ := exists_isModel hD ι hι hlam hlamc
  choose c hc using hAm
  have hζs := _root_.Bundle.isSmoothEmbedding_zeroSection (I := I) (n := ∞)
    (F := ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) (by simp)
  let ζ : SmoothEmbedding I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞ Λ
      (TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) :=
    ⟨⟨zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V), hζs.contMDiff⟩, hζs⟩
  have hC := isContactDistribution_cartanDistribution (I := I) (V := V) (n := ∞)
  exact ζ.exists_partialDiffeomorph_comp_eq_map_mfderiv_eq hC.isContMDiffDistribution
    hD.isContMDiffDistribution (fun q ↦ hC.bijective_distributionLeviForm _) ι.contMDiff
    ι.isEmbedding.isInducing hAs (fun q ↦ ((hc q).map hι).2.1) (fun q ↦ ((hc q).map hι).1)
    (fun q ↦ ((hc q).map hι).2.2.choose) (fun q ↦ ((hc q).map hι).2.2.choose_spec)

end TauCeti.SmoothEmbedding
