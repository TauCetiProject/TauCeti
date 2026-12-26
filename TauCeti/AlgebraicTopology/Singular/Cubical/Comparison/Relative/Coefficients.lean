/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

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
* `TopPair.exists_map_eq_ofCube_sub_boundary`: if `Hₙ(X, A; k)` vanishes, every relative `n`-cube is
  a boundary modulo chains of `A`, with coefficients in every ring that receives a homomorphism
  from `k`.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe u

namespace TopPair

variable {k k' k'' : Type u} [Ring k] [Ring k'] [Ring k''] {P : TopPair.{u}} {n : ℕ}

/-- Change of coefficients carries a chain representing a relative class to a chain representing
some relative class. -/
private theorem exists_isCubicalRepresentative_mapRingHom (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) :
    ∃ ν, P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) ν := by
  cases n with
  | zero => exact exists_isCubicalRepresentative_of_dim_zero _
  | succ m =>
    obtain ⟨a, ha⟩ := h.exists_map_eq_boundary
    refine exists_isCubicalRepresentative_of_map_eq_boundary _
      (NormalizedCubicalChain.mapRingHom _ φ m a) ?_
    rw [← NormalizedCubicalChain.mapRingHom_map, ha, NormalizedCubicalChain.mapRingHom_boundary]

/-- Change of coefficients carries a chain representing the zero class to a chain representing the
zero class: relative boundaries go to relative boundaries. -/
private theorem IsCubicalRepresentative.mapRingHom_zero (φ : k →+* k')
    {c : NormalizedCubicalChain P.fst k n} (h : P.IsCubicalRepresentative k c 0) :
    P.IsCubicalRepresentative k' (NormalizedCubicalChain.mapRingHom P.fst φ n c) 0 := by
  obtain ⟨a, b, hb⟩ := h.eq_zero_iff_exists_map_eq.1 rfl
  obtain ⟨ν, hν⟩ := exists_isCubicalRepresentative_mapRingHom φ h
  -- `φ c` is the boundary of `φ a` up to the chain `φ b` of the subspace.
  obtain rfl := hν.eq_zero_iff_exists_map_eq.2 ⟨NormalizedCubicalChain.mapRingHom _ φ (n + 1) a,
    NormalizedCubicalChain.mapRingHom _ φ n b, by
      rw [← NormalizedCubicalChain.mapRingHom_map, hb, map_sub,
        NormalizedCubicalChain.mapRingHom_boundary]⟩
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
  have h0 := IsCubicalRepresentative.mapRingHom_zero φ (by simpa only [sub_self] using h.sub h')
  exact sub_eq_zero.1 ((hν.sub hν').unique
    (map_sub (NormalizedCubicalChain.mapRingHom P.fst φ n) c c' ▸ h0))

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
    refine (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ (hc.add hc')).unique ?_
    exact (map_add (NormalizedCubicalChain.mapRingHom P.fst φ n) c c').symm ▸
      (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc).add
        (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc')
  map_smul' a μ := by
    obtain ⟨c, hc⟩ := exists_isCubicalRepresentative k P μ
    refine (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ (hc.smul a)).unique ?_
    exact (map_smulₛₗ (NormalizedCubicalChain.mapRingHom P.fst φ n) a c).symm ▸
      (isCubicalRepresentative_cubicalHomologyMapRingHomFun φ hc).smul (φ a)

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

/-- **Relative cubes bound when relative homology vanishes.** If `Hₙ(X, A; k) = 0`, then a singular
`n`-cube `c` of `X` with boundary in `A` is the boundary of a chain of `X` up to a chain of `A`,
with coefficients in any ring `R` that receives a homomorphism from `k`. -/
theorem exists_map_eq_ofCube_sub_boundary {R : Type*} [Ring R] (φ : k →+* R)
    (hP : IsZero (P.singularHomology (ModuleCat.of k k) n)) {c : SingularCube P.fst n}
    (hc : Set.MapsTo c (Cube.boundary (Fin n)) (Set.range P.map)) :
    ∃ (a : NormalizedCubicalChain P.fst R (n + 1)) (b : NormalizedCubicalChain P.snd R n),
      NormalizedCubicalChain.map R P.map.hom n b =
        NormalizedCubicalChain.ofCube P.fst R c - NormalizedCubicalChain.boundary P.fst R n a := by
  obtain ⟨μ, hμ⟩ := exists_isCubicalRepresentative_ofCube k c hc
  have := ModuleCat.subsingleton_of_isZero (hP.of_iso (singularCubicalHomologyIso k P n).symm)
  obtain ⟨a, b, hab⟩ := hμ.eq_zero_iff_exists_map_eq.1 (Subsingleton.elim μ 0)
  refine ⟨NormalizedCubicalChain.mapRingHom _ φ _ a, NormalizedCubicalChain.mapRingHom _ φ _ b, ?_⟩
  rw [← NormalizedCubicalChain.mapRingHom_map, hab, map_sub,
    NormalizedCubicalChain.mapRingHom_boundary, NormalizedCubicalChain.mapRingHom_ofCube]

end TopPair
