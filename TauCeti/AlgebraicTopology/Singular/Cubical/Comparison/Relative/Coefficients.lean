/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
import TauCeti.Algebra.Homology.ModuleCat.Cokernel

/-!
# Change of coefficients in relative cubical homology

A ring homomorphism `φ : k →+* k'` applies coefficientwise to normalized cubical chains
(`TauCeti.NormalizedCubicalChain.mapRingHom`), commuting with boundaries and push-forwards. So it
carries relative cycles of a pair `(X, A)` to relative cycles and relative boundaries to relative
boundaries, and induces a `φ`-semilinear map on relative cubical homology

`φ_* : Hₙ(X, A; k) → Hₙ(X, A; k')`

(`TopPair.cubicalHomologyMapRingHom`). It is characterized by its effect on representatives: if a
chain `c` represents `μ`, then `φ c` represents `φ_* μ`
(`TopPair.IsCubicalRepresentative.mapRingHom`). For instance the class of a relative cube goes to
the class of the same cube (`NormalizedCubicalChain.mapRingHom_ofCube`).

The map is natural in maps of pairs (`TopPair.cubicalHomologyMapRingHom_homologyMap`) and
functorial in the ring homomorphism (`TopPair.cubicalHomologyMapRingHom_id`,
`TopPair.cubicalHomologyMapRingHom_comp`). With `φ = ℤ →+* R` it carries integral classes, such
as integral fundamental classes of manifolds relative to their boundary, to classes with
coefficients in any ring.

## Main definitions

* `TopPair.cubicalHomologyMapRingHom`: change of coefficients on relative cubical homology.

## Main results

* `TopPair.IsCubicalRepresentative.mapRingHom`: change of coefficients on representatives.
* `TopPair.cubicalHomologyMapRingHom_homologyMap`: naturality in maps of pairs.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe u

namespace TopPair

variable {k k' k'' : Type u} [Ring k] [Ring k'] [Ring k''] {P : TopPair.{u}} {n : ℕ}

/-! The lemmas `TopPair.IsCubicalRepresentative.add`, `.sub` and `.smul` are stated for elements
of the terms of the normalized cubical chain complex; the forms below state them for normalized
cubical chains, the same type up to unfolding, so that rewriting with the linearity of
`NormalizedCubicalChain.mapRingHom` applies to their conclusions. -/

private theorem isCubicalRepresentative_add {c c' : NormalizedCubicalChain P.fst k n}
    {μ μ' : (P.cubicalChainComplex k).homology n} (h : P.IsCubicalRepresentative k c μ)
    (h' : P.IsCubicalRepresentative k c' μ') : P.IsCubicalRepresentative k (c + c') (μ + μ') :=
  h.add h'

private theorem isCubicalRepresentative_sub {c c' : NormalizedCubicalChain P.fst k n}
    {μ μ' : (P.cubicalChainComplex k).homology n} (h : P.IsCubicalRepresentative k c μ)
    (h' : P.IsCubicalRepresentative k c' μ') : P.IsCubicalRepresentative k (c - c') (μ - μ') :=
  h.sub h'

private theorem isCubicalRepresentative_smul {c : NormalizedCubicalChain P.fst k n}
    {μ : (P.cubicalChainComplex k).homology n} (h : P.IsCubicalRepresentative k c μ) (a : k) :
    P.IsCubicalRepresentative k (a • c) (a • μ) :=
  h.smul a

/-- The boundary of a chain representing a relative class is a chain of the subspace. -/
private theorem boundary_mem_range_of_isCubicalRepresentative
    {c : NormalizedCubicalChain P.fst k (n + 1)} {μ : (P.cubicalChainComplex k).homology (n + 1)}
    (h : P.IsCubicalRepresentative k c μ) :
    ∃ a, NormalizedCubicalChain.map k P.map.hom n a =
      NormalizedCubicalChain.boundary P.fst k n c := by
  obtain ⟨r, hr, -⟩ := (isCubicalRepresentative_iff c μ).1 h
  have hd := ConcreteCategory.congr_hom ((P.cubicalChainComplex k).iCycles_d (n + 1) n) r
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hd
  have h0 := (HomologicalComplex.cokernel_d_π_f_apply_eq_zero_iff
    ((normalizedCubicalChainComplex k).map P.map) (n + 1) n c).1 ((congrArg _ hr).trans hd)
  obtain ⟨a, ha⟩ := h0
  exact ⟨a, (normalizedCubicalChainComplex_map_f_apply ..).symm.trans
    (ha.trans (normalizedCubicalChainComplex_obj_d_apply ..))⟩

/-- Change of coefficients carries a chain representing a relative class to a chain representing
some relative class. -/
private theorem exists_isCubicalRepresentative_mapRingHom (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) :
    ∃ ν, P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) ν := by
  cases n with
  | zero => exact exists_isCubicalRepresentative_of_dim_zero _
  | succ m =>
    obtain ⟨a, ha⟩ := boundary_mem_range_of_isCubicalRepresentative h
    refine exists_isCubicalRepresentative_of_d_mem _ ⟨NormalizedCubicalChain.mapRingHom _ φ m a, ?_⟩
    -- The degree `m + 1 - 1` of the boundary is `m` by definition.
    exact (normalizedCubicalChainComplex_map_f_apply ..).trans
      (((NormalizedCubicalChain.mapRingHom_map φ P.map.hom a).symm.trans (congrArg _ ha)).trans
        ((NormalizedCubicalChain.mapRingHom_boundary φ c).trans
          (normalizedCubicalChainComplex_obj_d_apply ..).symm))

/-- Change of coefficients carries a chain representing the zero class to a chain representing the
zero class: relative boundaries go to relative boundaries. -/
private theorem IsCubicalRepresentative.mapRingHom_zero (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} (h : P.IsCubicalRepresentative k c 0) :
    P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) 0 := by
  obtain ⟨a, b, hb⟩ := h.eq_zero_iff.1 rfl
  -- Read `a` and `b` as normalized cubical chains.
  obtain ⟨a, b, hb'⟩ : ∃ (a : NormalizedCubicalChain P.fst k (n + 1))
      (b : NormalizedCubicalChain P.snd k n),
      NormalizedCubicalChain.map k P.map.hom n b =
        c - NormalizedCubicalChain.boundary P.fst k n a :=
    ⟨a, b, (normalizedCubicalChainComplex_map_f_apply ..).symm.trans
      (hb.trans (congrArg (c - ·) (normalizedCubicalChainComplex_obj_d_apply ..)))⟩
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_mapRingHom φ h
  -- `φ c` is the boundary of `φ a` up to the chain `φ b` of the subspace.
  have hc : NormalizedCubicalChain.map k' P.map.hom n (NormalizedCubicalChain.mapRingHom _ φ n b) =
      NormalizedCubicalChain.mapRingHom P.fst φ n c -
        NormalizedCubicalChain.boundary P.fst k' n (NormalizedCubicalChain.mapRingHom _ φ (n + 1) a)
      := by
    rw [← NormalizedCubicalChain.mapRingHom_map, hb', map_sub,
      NormalizedCubicalChain.mapRingHom_boundary]
  obtain rfl := hν.eq_zero_iff.2 ⟨NormalizedCubicalChain.mapRingHom _ φ (n + 1) a,
    NormalizedCubicalChain.mapRingHom _ φ n b, (normalizedCubicalChainComplex_map_f_apply ..).trans
      (hc.trans (congrArg (_ - ·) (normalizedCubicalChainComplex_obj_d_apply ..).symm))⟩
  exact hν

/-- Change of coefficients carries two representatives of the same relative class to
representatives of the same relative class. -/
private theorem IsCubicalRepresentative.mapRingHom_unique (φ : k →+* k')
    {c c' : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) (h' : P.IsCubicalRepresentative k c' μ)
    {ν ν' : (P.cubicalChainComplex k').homology n}
    (hν : P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) ν)
    (hν' : P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c') ν') :
    ν = ν' := by
  have h0 := IsCubicalRepresentative.mapRingHom_zero φ
    (by simpa only [sub_self] using isCubicalRepresentative_sub h h')
  rw [map_sub] at h0
  exact (sub_eq_zero.1 ((isCubicalRepresentative_sub hν hν').unique h0))

variable (P) in
/-- The value of change of coefficients on a class, through the representative chosen by
`TopPair.exists_isCubicalRepresentative`. -/
private def cubicalHomologyMapRingHomFun (φ : k →+* k') (n : ℕ)
    (μ : (P.cubicalChainComplex k).homology n) : (P.cubicalChainComplex k').homology n :=
  (exists_isCubicalRepresentative_mapRingHom φ
    (exists_isCubicalRepresentative k P μ).choose_spec).choose

/-- The chosen value of change of coefficients is represented by the image of any representative.
-/
private theorem isCubicalRepresentative_cubicalHomologyMapRingHomFun (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) :
    P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c)
      (cubicalHomologyMapRingHomFun P φ n μ) := by
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_mapRingHom φ h
  have hc := (exists_isCubicalRepresentative k P μ).choose_spec
  have hd := (exists_isCubicalRepresentative_mapRingHom φ hc).choose_spec
  rwa [IsCubicalRepresentative.mapRingHom_unique φ h hc hν hd] at hν

variable (P) in
/-- **Change of coefficients in relative cubical homology.** A ring homomorphism `φ : k →+* k'`
induces the `φ`-semilinear map `Hₙ(X, A; k) → Hₙ(X, A; k')` sending the class of a relative cycle
`c` to the class of the relative cycle `φ c`, with coefficients changed along `φ`
(`TopPair.IsCubicalRepresentative.mapRingHom`). -/
def cubicalHomologyMapRingHom (φ : k →+* k') (n : ℕ) :
    (P.cubicalChainComplex k).homology n →ₛₗ[φ] (P.cubicalChainComplex k').homology n where
  toFun := cubicalHomologyMapRingHomFun P φ n
  map_add' μ μ' := by
    obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
    obtain ⟨c', hc'⟩ := exists_isCubicalRepresentative k P μ'
    refine (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ
      (isCubicalRepresentative_add hc hc')).unique ?_
    rw [map_add]
    exact isCubicalRepresentative_add (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc)
      (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc')
  map_smul' a μ := by
    obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
    refine (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ
      (isCubicalRepresentative_smul hc a)).unique ?_
    rw [map_smulₛₗ]
    exact isCubicalRepresentative_smul (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc)
      (φ a)

/-- **Change of coefficients on representatives.** If the chain `c` represents the relative class
`μ`, then the chain `φ c`, with coefficients changed along `φ`, represents `φ_* μ`. -/
theorem IsCubicalRepresentative.mapRingHom (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) :
    P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c)
      (P.cubicalHomologyMapRingHom φ n μ) :=
  isCubicalRepresentative_cubicalHomologyMapRingHomFun φ h

/-- `φ_* μ` is the class represented by `φ c` for any representative `c` of `μ`. -/
theorem cubicalHomologyMapRingHom_eq_of_isCubicalRepresentative (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) {ν : (P.cubicalChainComplex k').homology n}
    (hν : P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) ν) :
    P.cubicalHomologyMapRingHom φ n μ = ν :=
  (h.mapRingHom φ).unique hν

variable (P) in
/-- Change of coefficients along the identity is the identity. -/
@[simp]
theorem cubicalHomologyMapRingHom_id (n : ℕ) :
    P.cubicalHomologyMapRingHom (RingHom.id k) n = LinearMap.id := by
  ext μ
  obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
  refine cubicalHomologyMapRingHom_eq_of_isCubicalRepresentative _ hc ?_
  rwa [NormalizedCubicalChain.mapRingHom_id]

variable (P) in
/-- Change of coefficients is functorial in the ring homomorphism. -/
theorem cubicalHomologyMapRingHom_comp (φ : k →+* k') (ψ : k' →+* k'') (n : ℕ)
    (μ : (P.cubicalChainComplex k).homology n) :
    P.cubicalHomologyMapRingHom (ψ.comp φ) n μ =
      P.cubicalHomologyMapRingHom ψ n (P.cubicalHomologyMapRingHom φ n μ) := by
  obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
  refine cubicalHomologyMapRingHom_eq_of_isCubicalRepresentative _ hc ?_
  have e : NormalizedCubicalChain.mapRingHom P.fst (ψ.comp φ) n c =
      NormalizedCubicalChain.mapRingHom P.fst ψ n (NormalizedCubicalChain.mapRingHom P.fst φ n c) :=
    letI : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
    LinearMap.congr_fun (NormalizedCubicalChain.mapRingHom_comp (φ := φ) (ψ := ψ) n) c
  rw [e]
  exact (hc.mapRingHom φ).mapRingHom ψ

/-- **Change of coefficients is natural in maps of pairs**: it commutes with the maps of relative
cubical homology induced by a map of pairs. -/
theorem cubicalHomologyMapRingHom_homologyMap {P' : TopPair.{u}} (f : P ⟶ P') (φ : k →+* k')
    (n : ℕ) (μ : (P.cubicalChainComplex k).homology n) :
    P'.cubicalHomologyMapRingHom φ n
        (HomologicalComplex.homologyMap (cubicalChainComplexMap k f) n μ) =
      HomologicalComplex.homologyMap (cubicalChainComplexMap k' f) n
        (P.cubicalHomologyMapRingHom φ n μ) := by
  obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
  refine cubicalHomologyMapRingHom_eq_of_isCubicalRepresentative _ (hc.map f) ?_
  rw [NormalizedCubicalChain.mapRingHom_map]
  exact (hc.mapRingHom φ).map f

end TopPair
