/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
public import TauCeti.RingTheory.Regular.Tor
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Bockstein

/-!
# Bocksteins of cross products and the Künneth sequence

Let `r` be a regular element of a commutative ring `k` and let `β` be the Bockstein homomorphism
`Hₙ₊₁(-; k/r) ⟶ Hₙ(-; k)` of `0 ⟶ k ⟶ k ⟶ k/r ⟶ 0`, whose first map is multiplication by `r`. For
`x ∈ Hₚ₊₁(X; k/r)` and `y ∈ H_{q+1}(Y; k/r)`, the class `β (x × y)` of `H_{p+q+1}(X × Y; k)` is in
general not a sum of cross products. Its image under the map
`Hₘ₊₁(X × Y; k) ⟶ ⨁_{p + q = m} Tor₁(Hₚ(X; k), H_q(Y; k))` of the Künneth sequence is computed here:
it is `(-1)^p` times Mac Lane's element `⟨β x, r, β y⟩` of `Tor₁` for the `r`-torsion classes `β x`
and `β y` (`ModuleCat.torOneMk`), in the summand `(p, q)`. No finiteness is assumed of the homology
of `X` and `Y`.

By `TopCat.exact_singularHomologyBocksteinOfRegular_lsmul` every pair of `r`-torsion classes is of
the form `β x`, `β y`, so this describes all elements `⟨u, r, v⟩` for homology classes by
Bocksteins. If `u ∈ Hₚ(X; k)` and `v ∈ H_q(Y; k)` have annihilators `(ϖ ^ i)` and `(ϖ ^ j)`, for a
regular element `ϖ`, then with `d = min i j` the classes `ϖ ^ (i - d) • u` and `ϖ ^ (j - d) • v` are
killed by `ϖ ^ d`. If they are the Bocksteins `β_d x` and `β_d y` of `ϖ ^ d`, then `β_d (x × y)`
maps to the image of a generator of `Tor₁(⟨u⟩, ⟨v⟩) ≅ k/ϖ ^ d` under the inclusions of `⟨u⟩` and
`⟨v⟩`.

Over a principal ideal domain the elements `⟨u, r, v⟩` generate the `Tor₁` terms
(`ModuleCat.eq_top_of_forall_torOneMk_mem`), while the kernel of the map to these terms is generated
by cross products. So cross products and Bocksteins of cross products generate the homology of
`X × Y` in positive degrees.

## Main results

* `TopCat.singularHomologyToTor_singularHomologyBocksteinOfRegular`: the image of the Bockstein of a
  cross product under the map to `Tor₁`, for coefficients in modules `M` and `N`.
* `TopCat.singularHomologyKunnethUnitShortComplex_g_singularHomologyBocksteinOfRegular`: the same
  for coefficients in a hereditary commutative ring.
* `TopCat.exists_generator_Tor_eq_singularHomologyBocksteinOfRegular` and
  `TopCat.exists_generator_Tor_eq_singularHomologyBocksteinPow`: that image as a generator of `Tor₁`
  of two cyclic submodules.
* `eq_top_of_forall_singularHomologyCross_mem_of_forall_singularHomologyBocksteinOfRegular_mem`
  (in the namespace `TopCat`): over a principal ideal domain, a submodule of `Hₘ₊₁(X × Y; k)`
  containing all cross products and all Bocksteins of cross products is everything.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math. 230
  (2022), Lemma 8.5, where the generators of the `Tor` terms are written as such Bocksteins.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B (the Künneth formula) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Submodule
open scoped Pointwise TensorProduct

universe w

namespace TopCat

variable {k : Type w} [CommRing k]

section

variable (X Y : TopCat.{w}) {M N P : ModuleCat.{w} k} {r : k}
  [∀ q, Projective (cokernel (((toSSet.obj Y).chainComplex N).iCycles q))]
  [∀ q, Projective (((toSSet.obj Y).chainComplex N).cycles q)]

omit [∀ q, Projective (cokernel (((toSSet.obj Y).chainComplex N).iCycles q))]
  [∀ q, Projective (((toSSet.obj Y).chainComplex N).cycles q)] in
/-- The shuffle maps with values in `P` and `P/r` commute with the reductions, when the pairing `c`
is the reduction of `μ`. -/
private lemma tensorHom_reduction_comp (μ : M ⊗ N ⟶ P)
    (c : ModuleCat.of k (QuotSMulTop r M) ⊗ ModuleCat.of k (QuotSMulTop r N) ⟶
      ModuleCat.of k (QuotSMulTop r P))
    (hc : ((M.smulShortComplex r).g ⊗ₘ (N.smulShortComplex r).g) ≫ c =
      μ ≫ (P.smulShortComplex r).g) :
    HomologicalComplex.tensorHom
        (X.singularChainComplexCoefficientShortComplex (M.smulShortComplex r)).g
        (Y.singularChainComplexCoefficientShortComplex (N.smulShortComplex r)).g ≫
        (shuffle X Y _ _ ≫ ((SSet.chainComplexFunctor _).map c).app (toSSet.obj (X ⊗ Y))) =
      (shuffle X Y M N ≫ ((SSet.chainComplexFunctor _).map μ).app (toSSet.obj (X ⊗ Y))) ≫
        ((X ⊗ Y).singularChainComplexCoefficientShortComplex (P.smulShortComplex r)).g := by
  have h := shuffle_coefficient_naturality X Y (M.smulShortComplex r).g (N.smulShortComplex r).g
  refine ((reassoc_of% h) _).trans ?_
  rw [← NatTrans.comp_app, ← Functor.map_comp, hc, Functor.map_comp, NatTrans.comp_app]
  -- the second object of `M.smulShortComplex r` is `M` by definition, and the maps of the
  -- coefficient sequence are by definition those of `SSet.chainComplexFunctor`
  exact (Category.assoc _ _ _).symm

/-- **The Bockstein of a cross product, through the Künneth `Tor` map.** Let `r` be regular on `k`
and on the modules `M`, `N` and `P ≅ M ⊗ N`, and let `c : M/r ⊗ N/r ⟶ P/r` be the reduction of
`μ : M ⊗ N ≅ P`. For `x ∈ Hₚ₊₁(X; M/r)` and `y ∈ H_{q+1}(Y; N/r)`, the map
`TopCat.singularHomologyToTor` sends the Bockstein of the cross product
`x × y ∈ H_{p+q+2}(X × Y; P/r)` to `(-1)^p` times Mac Lane's element `⟨β x, r, β y⟩`, for the
Bocksteins `β x` and `β y`, in the summand `Tor₁(Hₚ(X; M), H_q(Y; N))`. -/
theorem singularHomologyToTor_singularHomologyBocksteinOfRegular (hr : IsSMulRegular k r)
    (hM : IsSMulRegular M r) (hN : IsSMulRegular N r) (hP : IsSMulRegular P r) (μ : M ⊗ N ≅ P)
    (c : ModuleCat.of k (QuotSMulTop r M) ⊗ ModuleCat.of k (QuotSMulTop r N) ⟶
      ModuleCat.of k (QuotSMulTop r P))
    (hc : ((M.smulShortComplex r).g ⊗ₘ (N.smulShortComplex r).g) ≫ c =
      μ.hom ≫ (P.smulShortComplex r).g)
    {p q m : ℕ} (h : p + q = m)
    (x : ((singularHomologyFunctor _ (p + 1)).obj (ModuleCat.of k (QuotSMulTop r M))).obj X)
    (y : ((singularHomologyFunctor _ (q + 1)).obj (ModuleCat.of k (QuotSMulTop r N))).obj Y) :
    singularHomologyToTor X Y M N m
        (((singularHomologyFunctor _ (m + 1)).map μ.inv).app (X ⊗ Y)
          ((X ⊗ Y).singularHomologyBocksteinOfRegular hP (m + 1 + 1) (m + 1) rfl
            (singularHomologyCrossPairing (𝟙 (X ⊗ Y)) c (p + 1) (q + 1) (m + 1 + 1) (by lia)
              (x ⊗ₜ[k] y)))) =
      (-1 : ℤˣ) ^ p •
        GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{w} k) 1) (fun x ↦ x.1 + x.2)
          (fun p ↦ ((singularHomologyFunctor _ p).obj M).obj X)
          (fun q ↦ ((singularHomologyFunctor _ q).obj N).obj Y) p q m h
            (ModuleCat.torOneMk hr _ _
              ⟨_, X.singularHomologyBocksteinOfRegular_mem_torsionBy hM (p + 1) p rfl x⟩
              ⟨_, Y.singularHomologyBocksteinOfRegular_mem_torsionBy hN (q + 1) q rfl y⟩) := by
  obtain ⟨z, hz, hz'⟩ := exists_homologyToTor_eq_torOneMk_δ
    ((toSSet.obj X).chainComplex M) ((toSSet.obj Y).chainComplex N) hr
    (X.shortExact_singularChainComplexCoefficientShortComplex hM.smulShortComplex_shortExact)
    (X.singularChainComplexCoefficientShortComplex_smulShortComplex_f M r)
    (Y.shortExact_singularChainComplexCoefficientShortComplex hN.smulShortComplex_shortExact)
    (Y.singularChainComplexCoefficientShortComplex_smulShortComplex_f N r)
    ((X ⊗ Y).shortExact_singularChainComplexCoefficientShortComplex hP.smulShortComplex_shortExact)
    ((X ⊗ Y).singularChainComplexCoefficientShortComplex_smulShortComplex_f P r)
    _ _ (tensorHom_reduction_comp X Y μ.hom c hc) h x y
    ⟨_, X.singularHomologyBocksteinOfRegular_mem_torsionBy hM (p + 1) p rfl x⟩
    (LinearMap.congr_fun (X.singularHomologyBocksteinOfRegular_eq_δ hM (p + 1) p rfl) x).symm
    ⟨_, Y.singularHomologyBocksteinOfRegular_mem_torsionBy hN (q + 1) q rfl y⟩
    (LinearMap.congr_fun (Y.singularHomologyBocksteinOfRegular_eq_δ hN (q + 1) q rfl) y).symm
  have h₁ : (X ⊗ Y).singularHomologyBocksteinOfRegular hP (m + 1 + 1) (m + 1) rfl
      (singularHomologyCrossPairing (𝟙 (X ⊗ Y)) c (p + 1) (q + 1) (m + 1 + 1) (by lia)
        (x ⊗ₜ[k] y)) = ((singularHomologyFunctor _ (m + 1)).map μ.hom).app (X ⊗ Y)
          (homologyMap (shuffle X Y M N) (m + 1) z) := by
    refine (LinearMap.congr_fun ((X ⊗ Y).singularHomologyBocksteinOfRegular_eq_δ hP
      (m + 1 + 1) (m + 1) rfl) _).trans ?_
    rw [singularHomologyCrossPairing_eq_homologyCross_comp_homologyMap,
      CategoryTheory.Functor.map_id, SSet.chainComplexMap_id, Category.comp_id]
    refine hz.symm.trans ?_
    rw [TauCeti.singularHomologyFunctor_map_app]
    -- the objects of `singularHomologyFunctor` agree with the homology of chains only after
    -- unfolding, so `rw` cannot split the composite
    exact ConcreteCategory.congr_hom (homologyMap_comp (shuffle X Y M N) _ (m + 1)) z
  have h₂ : homologyMap (alexanderWhitney X Y M N) (m + 1)
      (homologyMap (shuffle X Y M N) (m + 1) z) = z :=
    ConcreteCategory.congr_hom
      (homologyMap_shuffle_comp_homologyMap_alexanderWhitney X Y M N (m + 1)) z
  have h₃ : ((singularHomologyFunctor _ (m + 1)).map μ.inv).app (X ⊗ Y)
      ((X ⊗ Y).singularHomologyBocksteinOfRegular hP (m + 1 + 1) (m + 1) rfl
        (singularHomologyCrossPairing (𝟙 (X ⊗ Y)) c (p + 1) (q + 1) (m + 1 + 1) (by lia)
          (x ⊗ₜ[k] y))) = homologyMap (shuffle X Y M N) (m + 1) z :=
    (congrArg _ h₁).trans (ConcreteCategory.congr_hom
      (μ.map_hom_inv_id_app (singularHomologyFunctor _ (m + 1)) (X ⊗ Y))
        (homologyMap (shuffle X Y M N) (m + 1) z))
  rw [h₃, singularHomologyToTor_def]
  rw [ComplexShape.ε_down_ℕ] at hz'
  refine Eq.trans ?_ hz'
  -- the left side is by definition `homologyToTor` applied to the left side of `h₂`: `rw` cannot
  -- split the composite, whose source is written with `singularHomologyFunctor`
  exact congrArg (homologyToTor ((toSSet.obj X).chainComplex M) ((toSSet.obj Y).chainComplex N) m)
    h₂

end

section Unit

variable [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1] (X Y : TopCat.{w})

/-- **The Bockstein of a cross product, through the Künneth `Tor` map**, with coefficients in a
hereditary commutative ring `k`: for `r` regular on `k`, `x ∈ Hₚ₊₁(X; k/r)` and
`y ∈ H_{q+1}(Y; k/r)`, the image of `β (x × y)` in `⨁_{p + q = m} Tor₁(Hₚ(X; k), H_q(Y; k))` is
`(-1)^p` times Mac Lane's element `⟨β x, r, β y⟩`, in the summand `(p, q)`. -/
theorem singularHomologyKunnethUnitShortComplex_g_singularHomologyBocksteinOfRegular {r : k}
    (hr : IsSMulRegular k r) {p q m : ℕ} (h : p + q = m)
    (x : ((singularHomologyFunctor _ (p + 1)).obj
      (ModuleCat.of k (QuotSMulTop r k))).obj X)
    (y : ((singularHomologyFunctor _ (q + 1)).obj
      (ModuleCat.of k (QuotSMulTop r k))).obj Y) :
    (singularHomologyKunnethUnitShortComplex k X Y m).g
        ((X ⊗ Y).singularHomologyBocksteinOfRegular (M := 𝟙_ _) hr (m + 1 + 1) (m + 1) rfl
          (singularHomologyCrossPairing (𝟙 (X ⊗ Y))
            (ModuleCat.ofHom (LinearMap.mul' k (QuotSMulTop r k))) (p + 1) (q + 1) (m + 1 + 1)
              (by lia) (x ⊗ₜ[k] y))) =
      (-1 : ℤˣ) ^ p •
        GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{w} k) 1) (fun x ↦ x.1 + x.2)
          (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
          (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) p q m h
            (ModuleCat.torOneMk hr _ _
              ⟨_, X.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) hr (p + 1) p rfl x⟩
              ⟨_, Y.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) hr (q + 1) q rfl
                y⟩) := by
  have := ModuleCat.projective_tensorUnit k
  have hc : (((𝟙_ (ModuleCat.{w} k)).smulShortComplex r).g ⊗ₘ
      ((𝟙_ (ModuleCat.{w} k)).smulShortComplex r).g) ≫
        ModuleCat.ofHom (LinearMap.mul' k (QuotSMulTop r k)) =
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ ((𝟙_ (ModuleCat.{w} k)).smulShortComplex r).g := by
    refine ModuleCat.hom_ext <| TensorProduct.ext' fun (a : k) (b : k) ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      LinearMap.mul'_apply, smul_eq_mul]
    -- the second map of `smulShortComplex r` on `k` is by definition the ring homomorphism
    -- `Ideal.Quotient.mk (r • ⊤)`
    exact (map_mul (Ideal.Quotient.mk (r • (⊤ : Ideal k))) a b).symm
  rw [ModuleCat.comp_apply]
  -- `𝟙_ (ModuleCat k)` is `k` by definition, so `hr` is regularity of `r` on the coefficients
  exact singularHomologyToTor_singularHomologyBocksteinOfRegular X Y hr hr hr hr
    (λ_ (𝟙_ (ModuleCat.{w} k))) _ hc h x y

variable {X Y}

/-- **The Künneth `Tor` image of the Bockstein of a cross product generates `Tor₁` of two cyclic
submodules.** Let `d`, `a` and `b` be regular on the hereditary commutative ring `k`, with `a` and
`b` coprime, and let `u ∈ Hₚ(X; k)` and `v ∈ H_q(Y; k)` have annihilators `(d * a)` and `(d * b)`.
If the Bocksteins of `x ∈ Hₚ₊₁(X; k/d)` and `y ∈ H_{q+1}(Y; k/d)` are `a • u` and `b • v`, then the
image of `β (x × y)` in the Künneth `Tor` term is that of a generator `g` of `Tor₁(⟨u⟩, ⟨v⟩)` with
annihilator `(d)`. -/
theorem exists_generator_Tor_eq_singularHomologyBocksteinOfRegular {d a b : k}
    (hd : IsSMulRegular k d) (ha : IsSMulRegular k a) (hb : IsSMulRegular k b)
    (hab : IsCoprime a b) {p q m : ℕ} (h : p + q = m)
    {u : ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X}
    {v : ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y}
    (hu : Ideal.torsionOf k _ u = Ideal.span {d * a})
    (hv : Ideal.torsionOf k _ v = Ideal.span {d * b})
    {x : ((singularHomologyFunctor _ (p + 1)).obj
      (ModuleCat.of k (QuotSMulTop d k))).obj X}
    {y : ((singularHomologyFunctor _ (q + 1)).obj
      (ModuleCat.of k (QuotSMulTop d k))).obj Y}
    (hx : X.singularHomologyBocksteinOfRegular (M := 𝟙_ _) hd (p + 1) p rfl x = a • u)
    (hy : Y.singularHomologyBocksteinOfRegular (M := 𝟙_ _) hd (q + 1) q rfl y = b • v) :
    ∃ g : ((Tor (ModuleCat.{w} k) 1).obj (ModuleCat.of k (span k {u}))).obj
        (ModuleCat.of k (span k {v})),
      span k {g} = ⊤ ∧ Ideal.torsionOf k _ g = Ideal.span {d} ∧
        GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{w} k) 1) (fun x ↦ x.1 + x.2)
          (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
          (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) p q m h
            (((Tor (ModuleCat.{w} k) 1).obj _).map (ModuleCat.ofHom (span k {v}).subtype)
              (((Tor (ModuleCat.{w} k) 1).map (ModuleCat.ofHom (span k {u}).subtype)).app _ g)) =
          (singularHomologyKunnethUnitShortComplex k X Y m).g
            ((X ⊗ Y).singularHomologyBocksteinOfRegular (M := 𝟙_ _) hd (m + 1 + 1) (m + 1) rfl
              (singularHomologyCrossPairing (𝟙 (X ⊗ Y))
                (ModuleCat.ofHom (LinearMap.mul' k (QuotSMulTop d k))) (p + 1) (q + 1) (m + 1 + 1)
                  (by lia) (x ⊗ₜ[k] y))) := by
  obtain ⟨g, hg, hgd, hgm⟩ := ModuleCat.exists_Tor_map_span_singleton_eq_torOneMk hd ha hb hab
    hu hv
    ⟨_, X.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) hd _ _ rfl x⟩ hx
    ⟨_, Y.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) hd _ _ rfl y⟩ hy
  refine ⟨(-1 : ℤˣ) ^ p • g, ?_, ?_, ?_⟩
  · rw [span_singleton_group_smul_eq, hg]
  · rw [← hgd]
    ext c
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff, smul_comm, smul_eq_zero_iff_eq]
  · rw [singularHomologyKunnethUnitShortComplex_g_singularHomologyBocksteinOfRegular X Y hd h x y,
      ← hgm]
    simp only [map_zsmul_unit]

/-- **The Künneth `Tor` generator from classes with annihilators `(ϖ ^ i)` and `(ϖ ^ j)`.** Let `ϖ`
be regular on the hereditary commutative ring `k`, for instance `ℓ` in `ℤ_ℓ`, let `u ∈ Hₚ(X; k)` and
`v ∈ H_q(Y; k)` have annihilators `(ϖ ^ i)` and `(ϖ ^ j)`, put `d = min i j`, and let `β_d` be the
Bockstein of `ϖ ^ d`. If `x ∈ Hₚ₊₁(X; k/ϖ ^ d)` and `y ∈ H_{q+1}(Y; k/ϖ ^ d)` satisfy
`β_d x = ϖ ^ (i - d) • u` and `β_d y = ϖ ^ (j - d) • v`, then the image of `β_d (x × y)` in the
Künneth `Tor` term is that of a generator `g` of `Tor₁(⟨u⟩, ⟨v⟩)` with annihilator `(ϖ ^ d)`. Such
`x` and `y` always exist (`TopCat.exact_singularHomologyBocksteinOfRegular_lsmul`). -/
theorem exists_generator_Tor_eq_singularHomologyBocksteinPow {ϖ : k}
    (hϖ : IsSMulRegular k ϖ) {i j p q m : ℕ} (h : p + q = m)
    {u : ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X}
    {v : ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y}
    (hu : Ideal.torsionOf k _ u = Ideal.span {ϖ ^ i})
    (hv : Ideal.torsionOf k _ v = Ideal.span {ϖ ^ j})
    {x : ((singularHomologyFunctor _ (p + 1)).obj
      (ModuleCat.of.{w} k (QuotSMulTop (ϖ ^ min i j) k))).obj X}
    {y : ((singularHomologyFunctor _ (q + 1)).obj
      (ModuleCat.of.{w} k (QuotSMulTop (ϖ ^ min i j) k))).obj Y}
    (hx : singularHomologyBocksteinPow (M := 𝟙_ _) hϖ X (min i j) p x = ϖ ^ (i - min i j) • u)
    (hy : singularHomologyBocksteinPow (M := 𝟙_ _) hϖ Y (min i j) q y = ϖ ^ (j - min i j) • v) :
    ∃ g : ((Tor (ModuleCat.{w} k) 1).obj (ModuleCat.of k (span k {u}))).obj
        (ModuleCat.of k (span k {v})),
      span k {g} = ⊤ ∧ Ideal.torsionOf k _ g = Ideal.span {ϖ ^ min i j} ∧
        GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{w} k) 1) (fun x ↦ x.1 + x.2)
          (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
          (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) p q m h
            (((Tor (ModuleCat.{w} k) 1).obj _).map (ModuleCat.ofHom (span k {v}).subtype)
              (((Tor (ModuleCat.{w} k) 1).map (ModuleCat.ofHom (span k {u}).subtype)).app _ g)) =
          (singularHomologyKunnethUnitShortComplex k X Y m).g
            (singularHomologyBocksteinPow (M := 𝟙_ _) hϖ (X ⊗ Y) (min i j) (m + 1)
              (singularHomologyCrossPairing (𝟙 (X ⊗ Y))
                (ModuleCat.ofHom (LinearMap.mul' k (QuotSMulTop (ϖ ^ min i j) k))) (p + 1) (q + 1)
                  (m + 1 + 1) (by lia) (x ⊗ₜ[k] y))) := by
  have hab : IsCoprime (ϖ ^ (i - min i j)) (ϖ ^ (j - min i j)) := by
    rcases le_total i j with hij | hij
    · simpa [hij] using isCoprime_one_left
    · simpa [hij] using isCoprime_one_right
  exact exists_generator_Tor_eq_singularHomologyBocksteinOfRegular (hϖ.pow _) (hϖ.pow _) (hϖ.pow _)
    hab h (by rw [hu, ← pow_add, Nat.add_sub_cancel' (min_le_left i j)])
    (by rw [hv, ← pow_add, Nat.add_sub_cancel' (min_le_right i j)]) hx hy

end Unit

section Generation

/-- **The homology of a product is generated by cross products and Bocksteins of cross products**,
over a principal ideal domain `k`. Let `T` contain an associate of every nonzero element of `k`.
Then a submodule of `Hₘ₊₁(X × Y; k)` is everything if it contains the cross products `a × b` of
classes with coefficients in `k` and, for `t ∈ T`, the Bocksteins `β (x × y)` of the cross products
of classes of positive degree with coefficients in `k/t`. For a discrete valuation ring `T` can be
the set of powers of a uniformizer. -/
theorem eq_top_of_forall_singularHomologyCross_mem_of_forall_singularHomologyBocksteinOfRegular_mem
    [IsDomain k] [IsPrincipalIdealRing k] {T : Set k}
    (hT : ∀ r : k, r ≠ 0 → ∃ t ∈ T, Associated r t) {X Y : TopCat.{w}} {m : ℕ}
    {S : Submodule k (((singularHomologyFunctor (ModuleCat.{w} k) (m + 1)).obj
      (𝟙_ (ModuleCat.{w} k))).obj (X ⊗ Y))}
    (hcross : ∀ p q (h : p + q = m + 1)
      (a : ((singularHomologyFunctor (ModuleCat.{w} k) p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
      (b : ((singularHomologyFunctor (ModuleCat.{w} k) q).obj (𝟙_ (ModuleCat.{w} k))).obj Y),
      ((singularHomologyFunctor (ModuleCat.{w} k) (m + 1)).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
        (X ⊗ Y) (singularHomologyCross (C := ModuleCat.{w} k) X Y (𝟙_ _) (𝟙_ _) p q (m + 1) h
          (a ⊗ₜ b)) ∈ S)
    (hbock : ∀ t ∈ T, ∀ (ht : IsSMulRegular k t) (p q) (h : p + q = m)
      (x : ((singularHomologyFunctor _ (p + 1)).obj (ModuleCat.of k (QuotSMulTop t k))).obj X)
      (y : ((singularHomologyFunctor _ (q + 1)).obj (ModuleCat.of k (QuotSMulTop t k))).obj Y),
      (X ⊗ Y).singularHomologyBocksteinOfRegular (M := 𝟙_ _) ht (m + 1 + 1) (m + 1) rfl
          (singularHomologyCrossPairing (𝟙 (X ⊗ Y))
            (ModuleCat.ofHom (LinearMap.mul' k (QuotSMulTop t k))) (p + 1) (q + 1) (m + 1 + 1)
              (by lia) (x ⊗ₜ[k] y)) ∈ S) :
    S = ⊤ := by
  have hE := singularHomologyKunnethUnitShortComplex_shortExact k X Y m
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hE.exact
  have hker : LinearMap.ker (singularHomologyKunnethUnitShortComplex k X Y m).g.hom ≤ S := by
    rw [hex.linearMap_ker_eq]
    simp only [ModuleCat.hom_comp, LinearMap.range_comp, map_le_iff_le_comap]
    exact range_singularHomologyKunneth_le_of_forall_singularHomologyCross_mem hcross
  suffices h : S.map (singularHomologyKunnethUnitShortComplex k X Y m).g.hom = ⊤ by
    rw [← comap_map_eq_self hker, h, comap_top]
  let S' := S.map (singularHomologyKunnethUnitShortComplex k X Y m).g.hom
  let Q : _ ⟶ ModuleCat.of k (_ ⧸ S') := ModuleCat.ofHom S'.mkQ
  have hQ : Q = 0 := by
    refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q h ↦ ?_
    rw [comp_zero]
    refine ModuleCat.hom_ext <| LinearMap.ker_eq_top.1 <|
      ModuleCat.eq_top_of_forall_torOneMk_mem hT fun t ht ht' u v ↦ ?_
    -- the torsion classes `u` and `v` are Bocksteins `β x` and `β y`
    obtain ⟨x, hx⟩ := (X.exact_singularHomologyBocksteinOfRegular_lsmul (M := 𝟙_ _) ht'
      (p + 1) p rfl _).1 u.property
    obtain ⟨y, hy⟩ := (Y.exact_singularHomologyBocksteinOfRegular_lsmul (M := 𝟙_ _) ht'
      (q + 1) q rfl _).1 v.property
    have hz : GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{w} k) 1) (fun x ↦ x.1 + x.2)
        (fun p ↦ ((singularHomologyFunctor _ p).obj (𝟙_ (ModuleCat.{w} k))).obj X)
        (fun q ↦ ((singularHomologyFunctor _ q).obj (𝟙_ (ModuleCat.{w} k))).obj Y) p q m h
          (ModuleCat.torOneMk ht' _ _ u v) ∈ S' := by
      have key := singularHomologyKunnethUnitShortComplex_g_singularHomologyBocksteinOfRegular
        X Y ht' h x y
      have hu : u = ⟨_, X.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) ht'
        (p + 1) p rfl x⟩ := Subtype.ext hx.symm
      have hv : v = ⟨_, Y.singularHomologyBocksteinOfRegular_mem_torsionBy (M := 𝟙_ _) ht'
        (q + 1) q rfl y⟩ := Subtype.ext hy.symm
      rw [hu, hv, ← Submodule.smul_mem_iff' _ ((-1 : ℤˣ) ^ p), ← key]
      exact Submodule.mem_map_of_mem (hbock t ht ht' p q h x y)
    -- the value of `Q` at `y` is by definition the class of `y` in the quotient by `S'`
    exact (Submodule.Quotient.mk_eq_zero _).2 hz
  exact S'.ker_mkQ.symm.trans (LinearMap.ker_eq_top.2 (congrArg ModuleCat.Hom.hom hQ))

end Generation

end TopCat
