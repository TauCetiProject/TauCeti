/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubledDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.GraphLagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.MatrixCoeff
import TauCeti.LinearAlgebra.Matrix.MapLeftInverse
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SupportCondition

/-!
# Lagrangians with a nonzero zero term at a clean doubled datum

Let `E` be a CM field with Weil data `W`, `V = (J, x)` and `T` hermitian spaces with adelic frames
of signs `s` on `n` and `s′` on `n′`, and `u` a unit of `Ô` with `conj u · u = -1`, so that
`V ⊕ V⁻` has Gram matrix `diag(J, −J)`. Let `Θ` be a form on the data of `Hom(V ⊕ V⁻, T)`
invariant under its rational vectors, and `L` a Lagrangian of `V ⊕ V⁻`.

A vector `(x, 0)` of `L` supported on `V` gives translations along which the zero term of `Θ`
along `L` at doubled data `f ⊠ c D f′` (`TauCeti.WeilData.doubledDatum`) does not change: moving
`f` by the Heisenberg operator of the map `Z ξᴴ J x_V`, for adelic `Z` and rational `ξ` whose
columns `(ξ_j, 0)` lie in `L`, is a translation along the frame `k` of the induced splitting of
`Hom(V ⊕ V⁻, T)`. When `f` is a clean datum (`TauCeti.WeilData.IsClean`) and the zero term at
the doubled datum of `f′` and `ω_{a,b}(g, 1) f` is nonzero, this forces `x = 0`: either all signs
agree and `J` is anisotropic, or `f` is a Schrödinger translate `Ψ·f₀` whose support pairs
nontrivially with these translations, so that the zero term would vanish
(`TauCeti.WeilData.map_schrodingerOp_eq_zero_of_mul_mul_invariant`). Hence `L` is the graph of a
rational isometry of `V` (`TauCeti.FramedHermitianSpace.exists_lagrangian_graphSplitting_eq_iff`).

The graph determines the isometry, as in `New.SiegelWeil.graphSplitting_lagrangian_injective`
(`TauCeti.FramedHermitianSpace.lagrangian_graphSplitting_injective`).

## Main results

* `TauCeti.WeilData.zeroTerm_doubledDatum_dataHeisenbergRep`: the zero term along `L` at the
  doubled datum of `f′` and `f` does not change when `f` is moved by `ϱ(Z ξᴴ J x_V)`, for columns
  `(ξ_j, 0)` of `ξ` in `L`.
* `TauCeti.WeilData.eq_zero_of_zeroTerm_ne_zero`: for a clean `f` and a nonzero zero term at the
  doubled datum of `f′` and `ω_{a,b}(g, 1) f`, every vector `(x, 0)` of `L` is zero.
* `TauCeti.WeilData.exists_lagrangian_graphSplitting_eq_of_zeroTerm_ne_zero`: under the same
  hypotheses `L` is the Lagrangian of the graph splitting of a rational isometry of `V`.

## Attribution

Adapted from `New.SiegelWeil.rho_fromCols_zero_doubleDatum`,
`New.SiegelWeil.zeroTerm_doubleDatum_rho`, `New.SiegelWeil.mul_eq_zero_of_zeroTerm_ne_zero` and
`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero` in
`grh/src/Lib/SiegelWeil/RallisInner/Doubling.lean` of https://github.com/lsernau/grh-lean at commit
`72fead1` (Apache 2.0). There the complete splitting is written in blocks and the theta functional
is the canonical one; here `Θ` is any lattice invariant form, the vectors of `L` on `V` are given
directly, and the linear algebra is that of
`TauCeti.FramedHermitianSpace.exists_lagrangian_graphSplitting_eq_iff`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField MeasureTheory
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace WeilData

open ReproducingModel FramedHermitianSpace

/-- With `K C = (ξ; 0)`, the map `Z Cᴴ (Kᴴ diag(J, −J)) diag(x, x′)` is `(Z ξᴴ J x, 0)`. -/
private theorem mul_conjTranspose_map_mul_fromBlocks {E R : Type*} [Field E] [StarRing E]
    [CommRing R] (φ : E →+* R) {n n' p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    {J : Matrix n n E} {ξ : Matrix n q E} {K : Matrix (n ⊕ n) p E} {C : Matrix p q E}
    (hKC : K * C = fromRows ξ 0) (Z : Matrix n' q R) (x x' : Matrix n n R) :
    Z * Cᴴ.map φ * ((Kᴴ * fromBlocks J 0 0 (-J)).map φ * fromBlocks x 0 0 x') =
      fromCols (Z * ((ξᴴ * J).map φ * x)) 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Cᴴ.map φ), ← Matrix.map_mul, ← Matrix.mul_assoc Cᴴ,
    ← conjTranspose_mul, hKC]
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks, fromCols_map,
    mul_fromCols]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} [DecidableEq (InfinitePlace E)]
  {u : (FiniteAdeleRing.integralAdeles (𝓞 E) E)ˣ} (hu : star u * u = -1)
  {V : FramedHermitianSpace E s} (T : FramedHermitianSpace E s')

/-- The Heisenberg operator of a map on `V ⊕ V⁻` that vanishes on `V⁻` moves only the factor `f`
of the doubled datum: `ϱ(Y, 0)(f ⊠ c D f′) = ϱ(Y) f ⊠ c D f′`. -/
private theorem dataHeisenbergRep_fromCols_zero_doubledDatum (c : ℂ)
    (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (f' f : W.spaceOfData (pairSigns s' s)) :
    W.dataHeisenbergRep (pairSigns s' (Sum.elim s (-s))) (adelicUncurry E n' (n ⊕ n)
        (fromCols Y.1 0, fromCols Y.2 0)) (W.doubledDatum hu c f' f) =
      W.doubledDatum hu c f' (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n Y) f) := by
  have h := adelicSplitEquiv_adelicUncurry (e := Equiv.refl (n ⊕ n)) (A := Y)
    (C := (0 : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]))
  simp only [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, Prod.fst_zero, Prod.snd_zero,
    map_zero] at h
  rw [doubledDatum_apply, doubledDatum_apply, dataHeisenbergRep_boxProd, ← h,
    ContinuousAddEquiv.symm_apply_apply]
  simp

variable {Θ : W.spaceOfData (pairSigns s' (Sum.elim s (-s))) →L[ℂ] ℂ}
  {L : Submodule E (n ⊕ n → E)}

/-- **The zero term along `L` is invariant along `L ∩ V`.** Let `Θ` be invariant under the
rational vectors of `Hom(V ⊕ V⁻, T)` and let the columns `(ξ_j, 0)` of a rational `n × q` matrix
`ξ` lie in the Lagrangian `L` of `V ⊕ V⁻`. Then the zero term of `Θ` along `L` at the doubled
datum of `f′` and `f` does not change when `f` is moved by the Heisenberg operator of the adelic
map `Z ξᴴ J x_V`, for any adelic `n′ × q` matrix `Z`. -/
theorem zeroTerm_doubledDatum_dataHeisenbergRep
    (hL : (V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).gram.IsLagrangian L)
    (hΘ : IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ)
    {q : Type*} [Fintype q] {ξ : Matrix n q E} (hξ : ∀ j, Sum.elim (fun i ↦ ξ i j) 0 ∈ L)
    (Z : Matrix n' q (InfiniteAdeleRing E) × Matrix n' q 𝔸ᶠ[E]) (c : ℂ)
    (f' f : W.spaceOfData (pairSigns s' s)) :
    hL.zeroTerm T W Θ (W.doubledDatum hu c f' (W.dataHeisenbergRep (pairSigns s' s)
        (adelicUncurry E n' n
          (Z.1 * ((ξᴴ * V.gram).map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
            Z.2 * ((ξᴴ * V.gram).map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f)) =
      hL.zeroTerm T W Θ (W.doubledDatum hu c f' f) := by
  set V₂ := V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))
  set P := hL.chosenSplitting V₂.isHermitian_gram V₂.isUnit_gram
  have hP : P.lagrangian = L := hL.lagrangian_chosenSplitting _ _
  -- The columns of `(ξ; 0)` are combinations `K C` of the columns of the frame `K` of `P`.
  have hv (j : q) : ∃ v, P.k *ᵥ v = Sum.elim (fun i ↦ ξ i j) 0 := by
    simpa [← hP, CompleteSplitting.lagrangian_def] using hξ j
  choose v hv using hv
  have hKC : P.k * of (fun r j ↦ v j r) = fromRows ξ 0 := by
    ext (i | i) j <;> simp only [Matrix.mul_apply, of_apply, fromRows_apply_inl, fromRows_apply_inr,
      Matrix.zero_apply] <;> exact congrFun (hv j) _
  obtain ⟨μ, hμ₁, hμ₂⟩ : ∃ μ : Measure (((n' × Fin (Module.finrank E L) → InfiniteAdeleRing E) ×
      (n' × Fin (Module.finrank E L) → 𝔸ᶠ[E])) ⧸
        (standard E (n' × Fin (Module.finrank E L))).rationalVectors.range),
      IsProbabilityMeasure μ ∧ μ.IsAddRightInvariant :=
    ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self⟩, inferInstance⟩
  -- The map `(Z ξᴴ J x_V, 0)` is the vector `x⁻¹ k b` of the induced splitting at `Z Cᴴ`.
  have hvec := ((P.copy rfl gram_standard).homSource_kVec T
    (Z.1 * (of fun r j ↦ v j r)ᴴ.map (algebraMap E _),
      Z.2 * (of fun r j ↦ v j r)ᴴ.map (algebraMap E _)))
  simp only [IsotropicSplitting.lCoord_def, IsotropicSplitting.copy_k, V₂, gram_sum, gram_neg,
    frame_sum, coe_fromBlocksGL, mul_conjTranspose_map_mul_fromBlocks _ hKC] at hvec
  rw [← dataHeisenbergRep_fromCols_zero_doubledDatum, hL.zeroTerm_eq_mixedValue_zero T W hΘ P hP μ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hΘ,
    CompleteSplitting.mixedValue_zero_apply T W _ μ hΘ, ← IsotropicSplitting.kMean_apply _ W μ hΘ,
    ← IsotropicSplitting.kMean_apply _ W μ hΘ, ← hvec,
    IsotropicSplitting.kMean_dataHeisenbergRep_kVec]

omit [DecidableEq (InfinitePlace E)] in
/-- At the finite places, the conjugate transpose of the row `xᴴ J y g` is the column `G x` of an
invertible matrix `G`. -/
private theorem exists_conjTranspose_eq_replicateCol (x : n → E) (y g : GL n 𝔸ᶠ[E]) :
    ∃ G : GL n 𝔸ᶠ[E], (((replicateCol Unit x)ᴴ * V.gram).map (algebraMap E 𝔸ᶠ[E]) *
        (y : Matrix n n _) * (g : Matrix n n _))ᴴ =
      replicateCol Unit ((G : Matrix n n _) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ x)) := by
  have h : IsUnit ((g : Matrix n n 𝔸ᶠ[E])ᴴ * (y : Matrix n n _)ᴴ *
      V.gram.map (algebraMap E 𝔸ᶠ[E])) :=
    ((Units.isUnit g).star.mul (Units.isUnit y).star).mul
      (V.isUnit_gram.map (algebraMap E 𝔸ᶠ[E]).mapMatrix)
  refine ⟨h.unit, ?_⟩
  rw [IsUnit.unit_spec, replicateCol_mulVec, conjTranspose_mul, conjTranspose_mul,
    ← conjTranspose_map _ (fun r ↦ algebraMap_star_comm r), conjTranspose_mul,
    conjTranspose_conjTranspose, V.isHermitian_gram.eq, Matrix.map_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
  rfl

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (a b : normOneAutomorphicCharacters E)

/-- **A nonzero zero term at a clean doubled datum leaves no vector of `L` on `V`.** Let `Θ` be
invariant under the rational vectors of `Hom(V ⊕ V⁻, T)`, `f` a clean datum and `L` a Lagrangian
of `V ⊕ V⁻` along which the zero term of `Θ` at the doubled datum of `f′` and `ω_{a,b}(g, 1) f`
is nonzero. Then every vector `(x, 0)` of `L` supported on `V` is zero. -/
theorem eq_zero_of_zeroTerm_ne_zero
    (hL : (V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).gram.IsLagrangian L)
    (hΘ : IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ)
    {c : ℂ} {f' f : W.spaceOfData (pairSigns s' s)} (hf : W.IsClean s s' f)
    {g : adelicUnitaryGroup E s}
    (h_ne : hL.zeroTerm T W Θ
      (W.doubledDatum hu c f' (W.pairWeilRep s s' a b h₄ h₇ (g, 1) f)) ≠ 0)
    {x : n → E} (hx : Sum.elim x 0 ∈ L) : x = 0 := by
  obtain hs | ⟨A, hA, Ψ, hΨ, f₀, w, rfl, h_supp⟩ := W.isClean_iff.1 hf
  · exact (V.exists_lagrangian_graphSplitting_eq_iff _ hL).1
      (V.exists_lagrangian_graphSplitting_eq_of_forall_sign_eq _ hs hL) x hx
  by_contra hx₀
  -- The zero term at the doubled datum of `f′` and `ω(g, 1) φ`, as a linear form in `φ`.
  let ℓ : W.spaceOfData (pairSigns s' s) →ₗ[ℂ] ℂ :=
    (hL.zeroTerm T W Θ).toLinearMap ∘ₗ (W.doubledDatum hu c f').toLinearMap ∘ₗ
      (W.pairWeilRep s s' a b h₄ h₇ (g, 1) : _ →ₗ[ℂ] _)
  -- The row `xᴴ J x_V g`, in each component.
  obtain ⟨G, hG⟩ := exists_conjTranspose_eq_replicateCol (V := V) x V.frame.2
    (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2
  set g₁ := ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E))
  set g₂ := ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E])
  set N := (replicateCol Unit x)ᴴ * V.gram
  set M₁ := N.map (algebraMap E (InfiniteAdeleRing E)) *
    (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) * g₁
  set M₂ := N.map (algebraMap E 𝔸ᶠ[E]) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) * g₂
  let M : Matrix Unit n 𝔸[E] := of fun i j ↦ (M₁ i j, M₂ i j)
  refine h_ne (W.map_schrodingerOp_eq_zero_of_mul_mul_invariant hA hΨ (1 : Matrix n' n' 𝔸[E]) M
    (ℓ := ℓ) (fun z φ ↦ ?_) (fun y hy ↦ ?_) f₀)
  · have hvec : ((adelicVectorEquiv (𝓞 E) E (n' × n)).symm
        fun k ↦ ((1 : Matrix n' n' 𝔸[E]) * z * M) k.1 k.2) =
        adelicUncurry E n' n (z.map Prod.fst * M₁, z.map Prod.snd * M₂) := by
      rw [Matrix.one_mul]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
        simp [M, Matrix.mul_apply, vec, mul_comm]
    have h := W.zeroTerm_doubledDatum_dataHeisenbergRep hu T hL hΘ (ξ := replicateCol Unit x)
      (fun _ ↦ by simpa using hx) (z.map Prod.fst, z.map Prod.snd) c f'
      (W.pairWeilRep s s' a b h₄ h₇ (g, 1) φ)
    simp only [ℓ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hvec,
      pairWeilRep_dataHeisenbergRep_adelicUncurry, M₁, M₂]
    convert h using 6
    simp [g₁, g₂, N, Matrix.mul_assoc]
  · obtain ⟨L', hL'⟩ := h_supp y hy
    have h := RingHom.conjTranspose_mul_mul_ne_zero (K := E)
      (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) (1 : GL n' 𝔸ᶠ[E]) G hx₀
      (U := of (Function.curry y)) ⟨L', hL'⟩
    have h₁ : (1 : Matrix n' n' 𝔸[E]).map Prod.snd = 1 :=
      Matrix.map_one _ Prod.snd_zero Prod.snd_one
    rwa [Units.val_one, ← h₁, ← hG] at h

/-- **A Lagrangian with a nonzero zero term at a clean doubled datum is a graph.** Let `Θ` be
invariant under the rational vectors of `Hom(V ⊕ V⁻, T)`, `f` a clean datum and `L` a Lagrangian
of `V ⊕ V⁻` along which the zero term of `Θ` at the doubled datum of `f′` and `ω_{a,b}(g, 1) f`
is nonzero. Then `L` is the graph `{(δ y, y)}` of a rational isometry `δ` of `V`. -/
theorem exists_lagrangian_graphSplitting_eq_of_zeroTerm_ne_zero
    (hL : (V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).gram.IsLagrangian L)
    (hΘ : IsLatticeInvariant
      ((V.sum (V.neg (coe_star_mul_self_eq_neg_one hu))).hom T).rationalVectors Θ)
    {c : ℂ} {f' f : W.spaceOfData (pairSigns s' s)} (hf : W.IsClean s s' f)
    {g : adelicUnitaryGroup E s}
    (h_ne : hL.zeroTerm T W Θ
      (W.doubledDatum hu c f' (W.pairWeilRep s s' a b h₄ h₇ (g, 1) f)) ≠ 0) :
    ∃ δ : unitaryGroupOf V.gram,
      (V.graphSplitting (coe_star_mul_self_eq_neg_one hu) δ).lagrangian = L :=
  (V.exists_lagrangian_graphSplitting_eq_iff _ hL).2 fun _ hx ↦
    W.eq_zero_of_zeroTerm_ne_zero hu T h₄ h₇ a b hL hΘ hf h_ne hx

end WeilData

end TauCeti
