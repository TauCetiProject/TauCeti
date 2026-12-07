/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.IndexFiltration

/-!
# The index first page of the Bott complex of a pulled-back Morse function

Every transport of the Bott data `TauCeti.BottChainData.morseBundle` of a Morse function pulled
back to a fibre bundle strictly lowers the rank, so the index filtration applies
(`TauCeti.BottChainData.indexSpectralSequence`). Its first page at rank `λ` and fibre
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
chains and `d₁` is the twisted Morse differential on it, up to the signs `(-1)^((λ_D + 1) n)`
removed by `TauCeti.morseProdTwistSign`
(`TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle`).

## Main results

* `TauCeti.BottChainData.restrictProj_differential_morseBundle`: one rank down, the Bott
  differential is given by the signed transports, so the first differential of the index spectral
  sequence is induced by them.
* `TauCeti.BottChainData.indexSpectralSequenceFirstPageXIsoX_hom_page_two_d_morseBundle`: for
  fibre chains with zero boundary it is the twisted Morse differential on the chains, up to the
  signs `(-1)^((λ_D + 1) n)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the filtrations of the Morse–Bott complex and their
  spectral sequences).
-/

public section

open Set

namespace TauCeti

variable {ι : Type*}

namespace BottChainData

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
      S C (j - 1) := by
  rw [morseBundle_boundary]
  exact hbS C j x hx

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
        (morseBundle_boundary_eq_zero hB) pq' k' hk').hom.hom
        (((((morseBundle rank n boundary hboundary transport htransport hchain
          hcomp).indexSpectralSequence (boundary_morseBundle_mem hbS)
          (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le).page 2).d
            pq pq') x)).val D =
      if (rank D : ℤ) = pq'.2 + 1 then
        ((rank D + 1 : ℤ) * n).negOnePow • ∑ C, transport C D
          ((((morseBundle rank n boundary hboundary transport htransport hchain
            hcomp).indexSpectralSequenceFirstPageXIsoX (boundary_morseBundle_mem hbS)
            (pushforward_morseBundle_mem htS) pushforward_morseBundle_eq_zero_of_rank_le
            (morseBundle_boundary_eq_zero hB) pq k hk).hom.hom x).val C)
      else 0 := by
  rw [indexSpectralSequenceFirstPageXIsoX_hom_page_two_d _ _ _ _ _ hp hq hk hk']
  simp only [restrictProj_apply, differential_morseBundle_apply, morseBundle_rank,
    natCast_mem_Ioc_intCast_iff, hB, LinearMap.zero_apply, smul_zero, zero_add]

end IndexFiltration

end BottChainData

end TauCeti
