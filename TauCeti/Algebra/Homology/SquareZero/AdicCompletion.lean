/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.RingTheory.AdicCompletion.Exactness
public import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Homology of adic completions of finite complexes

Let `I` be an ideal of a Noetherian commutative ring `R`, and let `d` be a square-zero endomorphism
of a finite `R`-module `M`. The completion `AdicCompletion.map I d` is a square-zero endomorphism
of `AdicCompletion I M` over `AdicCompletion I R`, and this file identifies its homology with the
completion of the homology `ker d ⧸ im d` of `d` (`LinearMap.homologyAdicCompletionEquiv`). The
cycles of the completion are the images of the completed cycles of `d`, and on these the
isomorphism is the completion of the class map `LinearMap.homologyπ`
(`LinearMap.homologyAdicCompletionEquiv_mk`); on the image of a cycle of `d` it is the
canonical map to the completion (`LinearMap.homologyAdicCompletionEquiv_mk_of`).

The proof uses that adic completion is exact on finite modules over a Noetherian ring, through the
Artin–Rees bound `AdicCompletion.exists_comap_pow_add_smul_top_le` and the filtration-shift
criteria of `TauCeti.RingTheory.AdicCompletion.Exactness`; unlike Mathlib's
`AdicCompletion.map_exact`, these put no universe constraint on the modules. Completing
`0 → ker d → M → im d → 0` identifies the completed cycles with the cycles of the completion
(`AdicCompletion.range_map_ker_subtype`); the completion of `M → im d` is onto, so the boundaries
of the completion are the completed boundaries (`AdicCompletion.range_map_eq_range_map_subtype`);
and completing `0 → im d → ker d → H → 0` computes the completion of the homology `H`.

For `R = 𝔽₂[U]` and `I = (U)`, whose completion is the power series ring `𝔽₂[[U]]`, this passes
from the homology of a finitely generated complex over `𝔽₂[U]` to the homology of its completion,
as for the minus flavours of Heegaard Floer homology. Finite generation is what makes completion
exact; complexes that are not finitely generated, such as the lattice complexes of negative-definite
plumbings, need a separate comparison of the two.

The isomorphism is natural in chain maps (`LinearMap.homologyAdicCompletionEquiv_comp_homologyMap`),
so a chain map between finite complexes inducing a bijection on homology still does so after
completion (`LinearMap.bijective_homologyMap_adicCompletionMap`).

## Main definitions

* `LinearMap.homologyAdicCompletionEquiv`: the homology of the completion of a square-zero
  endomorphism of a finite module over a Noetherian ring is the completion of its homology.

## Main results

* `LinearMap.homologyAdicCompletionEquiv_mk`: the isomorphism on classes of images of completed
  cycles.
* `LinearMap.homologyAdicCompletionEquiv_mk_of`: the isomorphism on classes of images of cycles of
  `d`.
* `LinearMap.homologyAdicCompletionEquiv_symm_map_homologyπ`,
  `LinearMap.homologyAdicCompletionEquiv_symm_of`: the inverse isomorphism on the same classes.
* `LinearMap.homologyAdicCompletionEquiv_comp_homologyMap`: naturality in chain maps.
* `LinearMap.bijective_homologyMap_adicCompletionMap`: completion preserves quasi-isomorphisms of
  finite complexes.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley, 1969,
  Proposition 10.12 (exactness of completion on finite modules over a Noetherian ring).
-/

public section

open Function

namespace LinearMap

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {d : M →ₗ[R] M} {e : N →ₗ[R] N}

/-- The boundaries of the completion of `d` are the image, under the completion of the inclusion of
the cycles of `d`, of the completion of the inclusion of the boundaries of `d`. -/
private theorem range_adicCompletionMap_eq_map (hd : d ∘ₗ d = 0) :
    range (AdicCompletion.map I d) =
      (range (AdicCompletion.map I d.boundariesInKer.subtype)).map
        (AdicCompletion.map I (ker d).subtype) := by
  -- The boundaries of `d`, as a submodule of the cycles, are isomorphic to its image.
  let ψ := Submodule.comapSubtypeEquivOfLe (range_le_ker_iff.2 hd)
  have hψ : (range d).subtype ∘ₗ ψ.toLinearMap = (ker d).subtype ∘ₗ d.boundariesInKer.subtype := by
    ext x
    simp [ψ]
  rw [AdicCompletion.range_map_eq_range_map_subtype, ← range_comp_of_range_eq_top _
      (range_eq_top.2 (AdicCompletion.map_surjective I ψ.surjective)), AdicCompletion.map_comp, hψ,
    ← AdicCompletion.map_comp, range_comp]

variable [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N]

/-- Over a Noetherian ring, completing the short exact sequence of the boundaries, the cycles and
the homology of `d` gives an exact sequence. -/
private theorem exact_adicCompletionMap_subtype_homologyπ (hd : d ∘ₗ d = 0) :
    Exact (AdicCompletion.map I d.boundariesInKer.subtype)
      (AdicCompletion.map I (d.homologyπ hd)) :=
  have ⟨_, hk⟩ :=
    AdicCompletion.exists_comap_pow_add_smul_top_le I d.boundariesInKer.injective_subtype
  AdicCompletion.map_exact_of_comap_pow_smul_top_le (d.exact_subtype_boundariesInKer_homologyπ hd)
    (d.homologyπ_surjective hd) hk

/-- The boundaries of the completion of `d`, inside its cycles, correspond to the completed
boundaries of `d` under `AdicCompletion.kerEquiv`. -/
private theorem map_boundariesInKer_kerEquiv_symm (hd : d ∘ₗ d = 0) :
    (AdicCompletion.map I d).boundariesInKer.map (AdicCompletion.kerEquiv I d).symm.toLinearMap =
      range (AdicCompletion.map I d.boundariesInKer.subtype) := by
  ext k
  rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm, Submodule.mem_comap,
    mem_boundariesInKer, LinearEquiv.coe_toLinearMap, AdicCompletion.coe_kerEquiv_apply,
    range_adicCompletionMap_eq_map I hd,
    ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective
      (AdicCompletion.map_injective_of_injective I (ker d).injective_subtype)]

/-- **Homology commutes with adic completion of finite complexes.** For a square-zero
endomorphism `d` of a finite module `M` over a Noetherian ring `R` and an ideal `I` of `R`, the
homology of the completion `AdicCompletion.map I d` is the completion of the homology of `d`, as
modules over `AdicCompletion I R`. -/
noncomputable def homologyAdicCompletionEquiv (hd : d ∘ₗ d = 0) :
    (AdicCompletion.map I d).homology (AdicCompletion.map_comp_map_eq_zero I hd) ≃ₗ[
      AdicCompletion I R] AdicCompletion I (d.homology hd) :=
  (Submodule.Quotient.equiv _ _ (AdicCompletion.kerEquiv I d).symm
    (map_boundariesInKer_kerEquiv_symm I hd)).trans
    ((exact_adicCompletionMap_subtype_homologyπ I hd).linearEquivOfSurjective
      (AdicCompletion.map_surjective I (d.homologyπ_surjective hd)))

/-- On the class of the image of a completed cycle `k` of `d`, the isomorphism
`homologyAdicCompletionEquiv` is the completion of the class map `LinearMap.homologyπ`. -/
@[simp]
theorem homologyAdicCompletionEquiv_mk (hd : d ∘ₗ d = 0) (k : AdicCompletion I (ker d))
    (hk : AdicCompletion.map I (ker d).subtype k ∈ ker (AdicCompletion.map I d)) :
    d.homologyAdicCompletionEquiv I hd
        (Submodule.Quotient.mk ⟨AdicCompletion.map I (ker d).subtype k, hk⟩) =
      AdicCompletion.map I (d.homologyπ hd) k := by
  have : (⟨AdicCompletion.map I (ker d).subtype k, hk⟩ : ker (AdicCompletion.map I d)) =
      AdicCompletion.kerEquiv I d k := Subtype.ext (AdicCompletion.coe_kerEquiv_apply I d k).symm
  simp only [homologyAdicCompletionEquiv, this, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, Function.Exact.linearEquivOfSurjective_apply]
  exact Submodule.liftQ_apply _ _ _

/-- On the class of a cycle `z` of `d`, the isomorphism `homologyAdicCompletionEquiv` is the
canonical map to the completion: it sends the class of the image of `z` in the completion to the
image of the class of `z`. -/
@[simp]
theorem homologyAdicCompletionEquiv_mk_of (hd : d ∘ₗ d = 0) {z : M} (hz : z ∈ ker d)
    (hz' : AdicCompletion.of I M z ∈ ker (AdicCompletion.map I d)) :
    d.homologyAdicCompletionEquiv I hd (Submodule.Quotient.mk ⟨AdicCompletion.of I M z, hz'⟩) =
      AdicCompletion.of I (d.homology hd) (Submodule.Quotient.mk ⟨z, hz⟩) := by
  have h : AdicCompletion.map I (ker d).subtype (AdicCompletion.of I (ker d) ⟨z, hz⟩) =
      AdicCompletion.of I M z := AdicCompletion.map_of _ _ _
  simp_rw [← h, homologyAdicCompletionEquiv_mk, AdicCompletion.map_of, homologyπ_apply]

/-- The inverse of `homologyAdicCompletionEquiv` sends the completed class of a completed cycle `k`
of `d` to the class of its image in the completion. -/
@[simp]
theorem homologyAdicCompletionEquiv_symm_map_homologyπ (hd : d ∘ₗ d = 0)
    (k : AdicCompletion I (ker d)) :
    (d.homologyAdicCompletionEquiv I hd).symm (AdicCompletion.map I (d.homologyπ hd) k) =
      Submodule.Quotient.mk
        ⟨AdicCompletion.map I (ker d).subtype k,
          AdicCompletion.range_map_ker_subtype I d ▸ mem_range_self _ k⟩ := by
  rw [LinearEquiv.symm_apply_eq, homologyAdicCompletionEquiv_mk]

/-- The inverse of `homologyAdicCompletionEquiv` sends the image in the completion of the class of
a cycle `z` of `d` to the class of the image of `z` in the completion. -/
@[simp]
theorem homologyAdicCompletionEquiv_symm_of (hd : d ∘ₗ d = 0) {z : M} (hz : z ∈ ker d) :
    (d.homologyAdicCompletionEquiv I hd).symm
        (AdicCompletion.of I (d.homology hd) (Submodule.Quotient.mk ⟨z, hz⟩)) =
      Submodule.Quotient.mk ⟨AdicCompletion.of I M z, by
        rw [mem_ker, AdicCompletion.map_of, mem_ker.1 hz, _root_.map_zero]⟩ := by
  rw [LinearEquiv.symm_apply_eq, homologyAdicCompletionEquiv_mk_of]

/-- **Naturality of `homologyAdicCompletionEquiv`.** For a chain map `f` from `(M, d)` to `(N, e)`,
the isomorphisms `homologyAdicCompletionEquiv` carry the map induced on homology by the completion
of `f` to the completion of the map induced by `f`. -/
theorem homologyAdicCompletionEquiv_comp_homologyMap (f : M →ₗ[R] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) :
    (e.homologyAdicCompletionEquiv I he).toLinearMap ∘ₗ
        homologyMap (AdicCompletion.map I f) (AdicCompletion.map_comp_map_eq_zero I hd)
          (AdicCompletion.map_comp_map_eq_zero I he)
          (AdicCompletion.map_comp_eq_comp_map I hf) =
      AdicCompletion.map I (homologyMap f hd he hf) ∘ₗ
        (d.homologyAdicCompletionEquiv I hd).toLinearMap := by
  -- The restriction of `f` to the cycles.
  let f' : ker d →ₗ[R] ker e := f.restrict fun _ ↦ map_mem_ker_of_comp_eq (d := d) (e := e) f hf
  have hf' : f ∘ₗ (ker d).subtype = (ker e).subtype ∘ₗ f' := (subtype_comp_restrict _).symm
  have hπ : e.homologyπ he ∘ₗ f' = homologyMap f hd he hf ∘ₗ d.homologyπ hd := by
    ext z
    simp [f', restrict_apply]
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨⟨_, hz⟩, rfl⟩ := (AdicCompletion.map I d).homologyπ_surjective _ c
  obtain ⟨k, rfl⟩ : _ ∈ range (AdicCompletion.map I (ker d).subtype) :=
    (AdicCompletion.range_map_ker_subtype I d).symm ▸ hz
  have hfk : AdicCompletion.map I f (AdicCompletion.map I (ker d).subtype k) =
      AdicCompletion.map I (ker e).subtype (AdicCompletion.map I f' k) := by
    rw [AdicCompletion.map_comp_apply, hf', ← AdicCompletion.map_comp_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, homologyMap_homologyπ, homologyπ_apply, homologyπ_apply,
    homologyAdicCompletionEquiv_mk]
  simp_rw [hfk, homologyAdicCompletionEquiv_mk, AdicCompletion.map_comp_apply, hπ]

/-- **Completion preserves quasi-isomorphisms of finite complexes.** If a chain map `f` from
`(M, d)` to `(N, e)` induces a bijection on homology, so does its completion. -/
theorem bijective_homologyMap_adicCompletionMap (f : M →ₗ[R] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hbij : Bijective (homologyMap f hd he hf)) :
    Bijective (homologyMap (AdicCompletion.map I f) (AdicCompletion.map_comp_map_eq_zero I hd)
      (AdicCompletion.map_comp_map_eq_zero I he)
      (AdicCompletion.map_comp_eq_comp_map I hf)) := by
  have h := congrArg DFunLike.coe (homologyAdicCompletionEquiv_comp_homologyMap I f hd he hf)
  rw [LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap] at h
  rw [← (e.homologyAdicCompletionEquiv I he).bijective.of_comp_iff', h]
  exact (AdicCompletion.map_bijective I hbij).comp (d.homologyAdicCompletionEquiv I hd).bijective

end LinearMap
