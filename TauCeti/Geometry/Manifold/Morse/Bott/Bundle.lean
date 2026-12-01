/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.IndexFiltration
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The Bott complex of a Morse function pulled back to a fibre bundle

Let `π : Z → B` be a smooth fibre bundle with `n`-dimensional fibres over a manifold carrying a
Morse function `f` with finitely many critical points `ι`, of indices `λ_C`. The pullback `f ∘ π`
is Morse–Bott with critical components the fibres `Z_C`, all of dimension `n`, of negative-normal
ranks `λ_C`. For a connection adapted to the data, the trajectories of `f ∘ π` from `Z_C` to `Z_D`
are the horizontal lifts of the base trajectories, `𝓜_Z(Z_C, Z_D) ≃ 𝓜_B(C, D) × Z_C`, and the
endpoint pushforward of a chain on `Z_C` is the sum over the base trajectories `u` from `C` to
`D` of their signs times the parallel transport of the chain along `u`.

This file records the algebraic output of this description and its consequences for the Bott
complex. The data are, for each critical point `C`, a module `N C` (the chains on the fibre `Z_C`)
with a square-zero boundary, and *transport* maps `T C D : N C → N D` that are chain maps, vanish
unless `λ_C = λ_D + 1`, and satisfy the twisted relation `∑_E T E D ∘ T C E = 0`, the counterpart
of `∂_Morse² = 0` for the signed transports along the broken base trajectories.
`TauCeti.BottChainData.morseBundle` is the Bott data with these pushforwards: as for the product
`TauCeti.BottChainData.morseProd`, which is the case of a constant fibre with transports
`T C D = c C D • id`, the correspondences join components of the same dimension whose ranks differ
by one, so the chain-degree shift vanishes and every broken face carries the sign `(-1)^(n λ_C)`,
and the face relation reduces to the twisted relation.

After reversing the negative-normal orientations of the components with
`n λ_C (λ_C + 1) / 2` odd (`TauCeti.morseProdTwistSign`), the Bott differential is the twisted
Morse differential `∑_C T C D x_C + (-1)^λ_D ∂ x_D` (`TauCeti.morseBundleDifferential`,
`TauCeti.BottChainData.differential_reorient_morseBundle`).

**The index first page.** Every transport strictly lowers the rank, so the index filtration
applies (`TauCeti.BottChainData.indexSpectralSequence`). Its first page at rank `λ` and fibre
degree `m` is `⊕_(λ_C = λ) H_m(N C)` (`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIso`),
and by `TauCeti.BottChainData.indexSpectralSequence_first_page_d_homologyπ` its first differential
sends the class of a cycle `z` on the components of rank `λ` to the class of the part of its Bott
differential on those of rank `λ - 1`. For the pulled-back data that part is the chain
`D ↦ (-1)^((λ_D + 1) n) ∑_C T C D (z C)` of signed transports, the boundary term staying in rank
`λ` (`TauCeti.BottChainData.restrictProj_differential_morseBundle`). That is, `d₁` is the base
Morse differential with coefficients in the fibre homology `L_m(C) = H_m(N C)`, each base
trajectory acting by the map that its transport induces on homology, up to the orientation signs
`(-1)^((λ_D + 1) n)` removed by `TauCeti.morseProdTwistSign`. When the chains on each fibre have
zero boundary, as for chains given by the fibre homology itself, the first page is the module of
chains and `d₁` is the twisted Morse differential on it
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle`).

For a local coefficient system on the base, the components
`TauCeti.IsAdaptedPseudoGradient.twistedMorseBoundaryMap` of the Morse boundary with local
coefficients have the shape of these transports: they are sums of signed parallel transports along
the base trajectories and vanish unless the index drops by one. Identifying the Bott complex of
geometric chains of a pullback Bott function with the data here, through the horizontal-lift
identification of its trajectory spaces, is not part of this file.

## Main definitions

* `TauCeti.BottChainData.morseBundle`: the Bott data of a Morse function pulled back to a bundle,
  from fibre chains and transports.
* `TauCeti.morseBundleDifferential`: the twisted Morse differential
  `∑_C T C D x_C + (-1)^λ_D ∂ x_D`.

## Main results

* `TauCeti.BottChainData.correspondence_morseBundle`,
  `TauCeti.BottChainData.differential_morseBundle_apply`: the correspondences and the Bott
  differential.
* `TauCeti.BottChainData.differential_reorient_morseBundle`: after the change of orientations, the
  Bott differential is the twisted Morse differential, which therefore squares to zero
  (`TauCeti.morseBundleDifferential_comp_morseBundleDifferential`).
* `TauCeti.BottChainData.restrictProj_differential_morseBundle`: one rank down, the Bott
  differential is given by the signed transports, so the first differential of the index spectral
  sequence is induced by them.
* `TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle`: for
  fibre chains with zero boundary it is the twisted Morse differential on the chains.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex of geometric chains) and §6.4
  (its filtrations and spectral sequences).
-/

public section

open Set

namespace TauCeti

variable {ι : Type*}

namespace BottChainData

section Semiring

variable [Fintype ι] {R : Type*} [Semiring R] {N : ι → Type*} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)] (rank : ι → ℕ) (n : ℕ) (boundary : ∀ C, N C →ₗ[R] N C)
  (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) (transport : ∀ C D, N C →ₗ[R] N D)
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)

omit [Fintype ι] in
include htransport in
/-- The composites `T E D ∘ T C E` of transports, with the sign of the broken face through `E` of
the Bott data with `n`-dimensional fibres, all carry the same sign `(-1)^(n λ_C)`. -/
private theorem negOnePow_smul_transport_comp_eq (C E D : ι) :
    (bottBrokenFaceExponent rank (fun _ ↦ n) C E D).negOnePow •
        (transport E D ∘ₗ transport C E) =
      ((n : ℤ) * rank C).negOnePow • (transport E D ∘ₗ transport C E) := by
  by_cases h : transport C E = 0
  · simp [h]
  · rw [negOnePow_bottBrokenFaceExponent_of_eq_add_one rank _ (htransport C E h) rfl]

/-- **The Bott data of a Morse function pulled back to a fibre bundle.** For a Morse function on
the base with critical points `ι` of indices `rank`, and a bundle with `n`-dimensional fibres whose
chains over the critical point `C` form the module `N C` with boundary `∂_C`, the pullback is
Morse–Bott with critical components the fibres over `ι`, all of dimension `n`. Its endpoint
pushforward from the fibre over `C` to the fibre over `D` is the transport `T C D`: the sum over
the base trajectories from `C` to `D` of their signs times the parallel transport along them. The
transports are chain maps, vanish unless the index drops by one, and satisfy the twisted relation
`∑_E T E D ∘ T C E = 0`. -/
def morseBundle : BottChainData R ι N where
  rank := rank
  dim _ := n
  boundary := boundary
  boundary_comp_boundary := hboundary
  pushforward := transport
  boundary_comp_pushforward C D := by
    have hshift : (bottDegreeShift rank C D).negOnePow • (transport C D ∘ₗ boundary C) =
        transport C D ∘ₗ boundary C := by
      by_cases h : transport C D = 0
      · simp [h]
      · rw [bottDegreeShift_eq_zero_of_eq_add_one rank (htransport C D h), Int.negOnePow_zero,
          one_smul]
    -- the broken faces all carry the sign `(-1)^(n λ_C)`, and cancel by the twisted relation
    rw [hshift, Finset.sum_congr rfl fun E _ ↦
        negOnePow_smul_transport_comp_eq rank n transport htransport C E D,
      ← Finset.smul_sum, hcomp, smul_zero, add_zero, hchain]

section morseBundle

@[simp]
theorem morseBundle_rank :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).rank = rank :=
  (rfl)

@[simp]
theorem morseBundle_dim :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).dim = fun _ ↦ n :=
  (rfl)

@[simp]
theorem morseBundle_boundary :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).boundary =
      boundary :=
  (rfl)

@[simp]
theorem morseBundle_pushforward :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).pushforward =
      transport :=
  (rfl)

/-- **The signed correspondences of the pulled-back data** are the transports with the sign
`(-1)^((λ_D + 1) n)`. -/
@[simp]
theorem correspondence_morseBundle (C D : ι) :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).correspondence C D =
      ((rank D + 1 : ℤ) * n).negOnePow • transport C D := by
  ext x
  rw [correspondence_apply, morseBundle_pushforward, LinearMap.smul_apply]
  by_cases h : transport C D = 0
  · simp [h]
  · rw [morseBundle_rank, morseBundle_dim,
      bottCorrespondenceExponent_of_eq_add_one rank (fun _ ↦ n) (htransport C D h)]

/-- **The Bott differential of the pulled-back data**: its component in `D` is
`(-1)^λ_D ∂_D x_D + (-1)^((λ_D + 1) n) ∑_C T C D x_C`. -/
theorem differential_morseBundle_apply (x : ∀ C, N C) (D : ι) :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).differential x D =
      (rank D : ℤ).negOnePow • boundary D (x D) +
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, transport C D (x C) := by
  simp [differential_apply, Finset.smul_sum]

variable {rank n boundary hboundary transport htransport hchain hcomp} in
/-- Every nonzero transport strictly lowers the rank: this is the hypothesis of the index
filtration `TauCeti.BottChainData.indexSpectralSequence`. -/
theorem pushforward_morseBundle_eq_zero_of_rank_le (C D : ι)
    (h : (morseBundle rank n boundary hboundary transport htransport hchain hcomp).rank C ≤
      (morseBundle rank n boundary hboundary transport htransport hchain hcomp).rank D) :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).pushforward C D =
      0 := by
  by_contra hne
  have := htransport C D hne
  simp only [morseBundle_rank] at h
  omega

variable {rank n boundary hboundary transport htransport hchain hcomp} in
/-- **The transports respect a grading of the fibre chains** when they preserve the degree: they
then shift it by `d_CD`, which vanishes wherever the transport is nonzero. This is the grading
hypothesis of `TauCeti.BottChainData.chainComplex`. -/
theorem pushforward_morseBundle_mem {S : ∀ C, ℤ → Submodule R (N C)}
    (hS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j) (C D : ι) (j : ℤ) (x : N C)
    (hx : x ∈ S C j) :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).pushforward C D x ∈
      S D (j + bottDegreeShift
        (morseBundle rank n boundary hboundary transport htransport hchain hcomp).rank C D) := by
  rw [morseBundle_pushforward, morseBundle_rank]
  by_cases h : transport C D = 0
  · simp [h]
  · rw [bottDegreeShift_eq_zero_of_eq_add_one rank (htransport C D h), add_zero]
    exact hS C D j x hx

end morseBundle

end Semiring

/-! ### The first page of the index spectral sequence -/

section IndexFiltration

variable [Fintype ι] {R : Type*} [Ring R] {N : ι → Type*} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)] (rank : ι → ℕ) (n : ℕ) (boundary : ∀ C, N C →ₗ[R] N C)
  (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) (transport : ∀ C D, N C →ₗ[R] N D)
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)

variable {S : ∀ C, ℤ → Submodule R (N C)}
  (hbS : ∀ C j, ∀ x ∈ S C j, boundary C x ∈ S C (j - 1))
  (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j)

variable {rank n boundary hboundary transport htransport hchain hcomp} in
include hbS in
/-- The boundaries of the fibre chains lower a grading by one, as
`TauCeti.BottChainData.chainComplex` requires, when they do so on each fibre. -/
theorem boundary_morseBundle_mem (C : ι) (j : ℤ) (x : N C) (hx : x ∈ S C j) :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).boundary C x ∈
      S C (j - 1) :=
  hbS C j x hx

/-- **The part of the Bott differential one rank down.** For a chain `x` vanishing on the fibres
over the critical points of index `q + 1`, such as a chain on those of index `q + 2`, the part of
its Bott differential on the fibres over the critical points of index `q + 1` is given by the
signed transports, `D ↦ (-1)^((λ_D + 1) n) ∑_C T C D (x C)`: the boundary term vanishes there
with `x`. With `TauCeti.BottChainData.indexSpectralSequence_first_page_d_homologyπ`, this says
that the first differential of the index spectral sequence sends the class of a cycle `z` to the
class of `D ↦ (-1)^((λ_D + 1) n) ∑_C T C D (z C)`: it is the base Morse differential with
coefficients in the homology of the fibre chains, each base trajectory acting by the map its
transport induces on homology. -/
theorem restrictProj_differential_morseBundle (q : ℤ) (x : ∀ C, N C)
    (hx : ∀ C, (rank C : ℤ) = q + 1 → x C = 0) :
    restrictProj R
        (fun C ↦ ((morseBundle rank n boundary hboundary transport htransport hchain hcomp).rank C :
          ℝ) ∈ Ioc (q : ℝ) ((q + 1 : ℤ) : ℝ))
        ((morseBundle rank n boundary hboundary transport htransport hchain hcomp).differential x) =
      fun D ↦ if (rank D : ℤ) = q + 1 then
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, transport C D (x C) else 0 := by
  funext D
  simp only [restrictProj_apply, differential_morseBundle_apply, morseBundle_rank,
    natCast_mem_Ioc_intCast_iff]
  split_ifs with hD
  · rw [hx D hD, map_zero, smul_zero, zero_add]
  · rfl

/-- **The first differential of the index spectral sequence for fibre chains with zero
boundary**, such as chains given by the fibre homology itself. Under the identifications of the
first page with the chains of the bands
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX`), the differential from `pq` to
`pq' = pq + (2, -1)` sends a chain `x` on the fibres over the critical points of index `pq.2 + 1`
to the chain `D ↦ (-1)^((λ_D + 1) n) ∑_C T C D (x C)` on the fibres over those of index
`pq'.2 + 1`: the twisted Morse differential, up to the signs removed by
`TauCeti.morseProdTwistSign`. -/
theorem indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle
    (hB : ∀ C, boundary C = 0) {pq pq' : ℤ × ℤ} {k k' : ℤ} (hp : pq'.1 = pq.1 + 2)
    (hq : pq.2 = pq'.2 + 1) (hk : pq.1 + pq.2 = -k) (hk' : pq'.1 + pq'.2 = -k')
    (x : (((morseBundle rank n boundary hboundary transport htransport hchain
      hcomp).indexSpectralSequence (boundary_morseBundle_mem hbS) (pushforward_morseBundle_mem htS)
        pushforward_morseBundle_eq_zero_of_rank_le).page 2).X pq)
    (D : ι) :
    (((morseBundle rank n boundary hboundary transport htransport hchain
        hcomp).indexSpectralSequenceFirstPageXIsoX (boundary_morseBundle_mem hbS)
        (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le
        (fun C ↦ by rw [morseBundle_boundary]; exact hB C) pq' k' hk').hom.hom
        (((((morseBundle rank n boundary hboundary transport htransport hchain
          hcomp).indexSpectralSequence (boundary_morseBundle_mem hbS)
          (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le).page 2).d
            pq pq') x)).val D =
      if (rank D : ℤ) = pq'.2 + 1 then
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, transport C D
          ((((morseBundle rank n boundary hboundary transport htransport hchain
            hcomp).indexSpectralSequenceFirstPageXIsoX (boundary_morseBundle_mem hbS)
            (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le
            (fun C ↦ by rw [morseBundle_boundary]; exact hB C) pq k hk).hom.hom x).val C)
      else 0 := by
  rw [indexSpectralSequenceFirstPageXIsoX_hom_page_two_d _ _ _ _ _ hp hq hk hk']
  simp only [restrictProj_apply, differential_morseBundle_apply, morseBundle_rank,
    natCast_mem_Ioc_intCast_iff, hB, LinearMap.zero_apply, smul_zero, zero_add]

end IndexFiltration

end BottChainData

/-! ### Orientation signs -/

section TwistSign

variable (rank : ι → ℕ) (n : ℕ)

/-- **The sign `(-1)^(n λ_C (λ_C + 1) / 2)`** of a component `C` of negative-normal rank `λ_C` in
the pullback of a Morse function to a bundle with `n`-dimensional fibres, such as its product with
an `n`-dimensional manifold. Over two components whose ranks differ by one these signs multiply to
`(-1)^((λ_D + 1) n)`, the sign of the correspondences of the pullback, so reversing the
negative-normal orientations of the components where it is `-1` removes the signs from the
correspondences. -/
def morseProdTwistSign (C : ι) : ℤˣ := ((n : ℤ) * ((rank C : ℤ) * (rank C + 1) / 2)).negOnePow

theorem morseProdTwistSign_def (C : ι) :
    morseProdTwistSign rank n C = ((n : ℤ) * ((rank C : ℤ) * (rank C + 1) / 2)).negOnePow :=
  (rfl)

/-- Over components whose ranks differ by one, the twist signs multiply to the sign
`(-1)^((λ_D + 1) n)` of the correspondences of the pullback. -/
theorem morseProdTwistSign_mul_morseProdTwistSign {C D : ι} (h : rank C = rank D + 1) :
    morseProdTwistSign rank n C * morseProdTwistSign rank n D =
      ((rank D + 1 : ℤ) * n).negOnePow := by
  -- the triangular numbers satisfy `(-1)^((k + 1)(k + 2) / 2) = (-1)^(k + 1) (-1)^(k (k + 1) / 2)`
  have hk := Int.negOnePow_mul_succ_div_two_succ (rank D)
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff] at hk
  rw [morseProdTwistSign_def, morseProdTwistSign_def, ← Int.negOnePow_add, Int.negOnePow_eq_iff, h]
  push_cast
  convert (hk.mul_left (n : ℤ)).add (even_two_mul ((n : ℤ) * ((rank D : ℤ) * (rank D + 1) / 2)))
    using 1
  ring

end TwistSign

/-! ### The twisted Morse differential -/

section Twisted

variable [Fintype ι] {R : Type*} [Semiring R] {N : ι → Type*} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)] (rank : ι → ℕ) (boundary : ∀ C, N C →ₗ[R] N C)
  (transport : ∀ C D, N C →ₗ[R] N D)

/-- **The twisted Morse differential** `∑_C T C D x_C + (-1)^λ_D ∂_D x_D` on `∀ C, N C`: the
Morse differential with coefficients in the chains of the fibres, each base trajectory acting by
transport, together with the boundaries of the fibre chains with the Koszul sign `(-1)^λ_D`. -/
def morseBundleDifferential : (∀ C, N C) →ₗ[R] (∀ C, N C) :=
  LinearMap.pi fun D ↦ ∑ C, transport C D ∘ₗ LinearMap.proj C +
    (rank D : ℤ).negOnePow • (boundary D ∘ₗ LinearMap.proj D)

@[simp]
theorem morseBundleDifferential_apply (x : ∀ C, N C) (D : ι) :
    morseBundleDifferential rank boundary transport x D =
      ∑ C, transport C D (x C) + (rank D : ℤ).negOnePow • boundary D (x D) := by
  simp [morseBundleDifferential, LinearMap.sum_apply]

variable (n : ℕ) (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0)
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)

include htransport in
/-- **The Bott complex of a pulled-back Morse function is the twisted Morse complex**: after
reversing the orientations of the negative-normal lines of the components `C` with
`n λ_C (λ_C + 1) / 2` odd, the Bott differential of `morseBundle` is the twisted Morse
differential `∑_C T C D x_C + (-1)^λ_D ∂_D x_D`. The Bott chain complexes before and after the
reversal are isomorphic by `TauCeti.BottChainData.chainComplexReorientIso`. -/
theorem BottChainData.differential_reorient_morseBundle :
    ((BottChainData.morseBundle rank n boundary hboundary transport htransport hchain
        hcomp).reorient (morseProdTwistSign rank n)).differential =
      morseBundleDifferential rank boundary transport := by
  ext x : 1
  funext D
  have hterm : ∀ C, (morseProdTwistSign rank n C * morseProdTwistSign rank n D) •
      ((rank D + 1 : ℤ) * n).negOnePow • transport C D (x C) = transport C D (x C) := by
    intro C
    by_cases h : transport C D = 0
    · simp [h]
    · rw [morseProdTwistSign_mul_morseProdTwistSign rank n (htransport C D h), smul_smul,
        ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, one_smul]
  simp only [BottChainData.differential_apply, BottChainData.correspondence_reorient,
    BottChainData.correspondence_morseBundle, BottChainData.reorient_rank,
    BottChainData.reorient_boundary, BottChainData.morseBundle_rank,
    BottChainData.morseBundle_boundary, LinearMap.smul_apply, hterm,
    morseBundleDifferential_apply, add_comm]

include hboundary htransport hchain hcomp in
/-- The twisted Morse differential squares to zero. -/
theorem morseBundleDifferential_comp_morseBundleDifferential :
    morseBundleDifferential rank boundary transport ∘ₗ
        morseBundleDifferential rank boundary transport = 0 := by
  rw [← BottChainData.differential_reorient_morseBundle rank boundary transport 0 hboundary
    htransport hchain hcomp]
  exact BottChainData.differential_comp_differential _

end Twisted

end TauCeti
